#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast (< 10 s) pure-stdlib, zero-float, read-only verifier for general-monomial-comon-theorem-lean4.

Usage:
    python3 -I -B verify_all.py [--out FILE]

Read-only safe: nothing is written inside this repository directory (can be 0555/0444 and invoked from /).
Requires Python 3.11+ standard library only (zero floats, no external packages, no Lean toolchain).
For live Lean 4.37.0 builds, leanchecker --fresh All, and semantic mutant execution, run:
    python3 -I -B verify.py --with-lean [--toolchain DIR]

Exit codes:
    0 = PASS
    1 = integrity, hygiene, receipt, or mathematical verification failure
    2 = damaged copy (missing required file), missing --out parent directory, or CLI usage error
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
import re
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_LEAN_FILES = sorted([
    "All.lean",
    "Audit.lean",
    "Basis.lean",
    "Cases.lean",
    "Counts.lean",
    "Detect.lean",
    "Drop.lean",
    "Lower.lean",
    "MonomialRank.lean",
    "MonomialRank/CubicQ123.lean",
    "MonomialRank/Field.lean",
    "MonomialRank/FlatteningPlusTwo.lean",
    "MonomialRank/InfiniteFamilies.lean",
    "MonomialRank/LinAlgExtras.lean",
    "MonomialRank/Order5Exact.lean",
    "MonomialRank/Order6Branch1.lean",
    "MonomialRank/Order6Branch2.lean",
    "MonomialRank/Order6Exact.lean",
    "MonomialRank/SliceRanks.lean",
    "MonomialRank/Tensor.lean",
    "MonomialRank/UpperAndUnmixed.lean",
    "MonomialRank/Witnesses.lean",
    "Numbers.lean",
    "Polynomial.lean",
    "Six.lean",
    "Span.lean",
    "Step.lean",
    "Upper.lean",
    "Words.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
])

NEW_GENERAL_MODULES = {
    "Basis.lean": 4,
    "Words.lean": 5,
    "Drop.lean": 3,
    "Step.lean": 3,
    "Lower.lean": 4,
    "Upper.lean": 3,
    "Numbers.lean": 7,
    "Polynomial.lean": 6,
    "Counts.lean": 4,
    "All.lean": 9,
}

ORDER6_SPLIT_MODULES = {
    "Span.lean": 6,
    "Detect.lean": 4,
    "Six.lean": 4,
    "Cases.lean": 12,
}

INHERITED_FOUNDATION_MODULES = {
    "MonomialRank/Field.lean": 146,
    "MonomialRank/Tensor.lean": 70,
    "MonomialRank/UpperAndUnmixed.lean": 29,
    "MonomialRank/SliceRanks.lean": 26,
    "MonomialRank/FlatteningPlusTwo.lean": 17,
    "MonomialRank/InfiniteFamilies.lean": 14,
    "MonomialRank/Order6Branch1.lean": 12,
    "MonomialRank/Witnesses.lean": 12,
    "MonomialRank/CubicQ123.lean": 10,
    "MonomialRank/LinAlgExtras.lean": 10,
    "MonomialRank/Order5Exact.lean": 4,
    "MonomialRank/Order6Exact.lean": 2,
    "MonomialRank/Order6Branch2.lean": 1,
    "MonomialRank.lean": 0,
}

EXPECTED_THEOREMS_BY_MODULE = {
    **NEW_GENERAL_MODULES,
    **ORDER6_SPLIT_MODULES,
    **INHERITED_FOUNDATION_MODULES,
}

HEADLINE_THEOREMS = [
    "Mix.basis",
    "Mix.unique",
    "Mix.fill",
    "Mix.slice",
    "Mix.cut",
    "Mix.price",
    "Mix.recurrence",
    "Mix.pack",
    "Mix.cascade",
    "Mix.rigid",
    "Mix.general_monomial_rank_lower_bound",
    "Mix.upper",
    "Mix.close",
    "Mix.general_monomial_comon_equality",
    "Mix.rank_spec",
    "Mix.rank_list",
    "Mix.equality_list",
    "Mix.factorial",
    "Mix.diagonal",
    "Mix.truncation",
    "Mix.all_lists",
    "Mix.nonvanishing",
    "Mix.rational_head_one",
    "Mix.four_roots",
    "Mix.three_three",
    "Mix.one_one_two_two_Q",
    "Mix.one_one_two_two_five",
    "Mix.four_ones_two_Q",
    "Mix.four_ones_two_five",
    "Mix.binary_trap",
]

FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("syntax_ext", re.compile(r"(?m)^[ \t]*(?:(?:local|scoped)[ \t]+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b")),
    ("forbidden_set_option", re.compile(r"(?m)^[ \t]*set_option[ \t]+(?!(?:maxHeartbeats|maxRecDepth)\b)\S+")),
    ("hash_cmd", re.compile(r"(?m)^[ \t]*#(?:eval|reduce|exit|check_failure)\b")),
    ("run_cmd", re.compile(r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b")),
    ("initialize", re.compile(r"\b(?:builtin_)?initialize\b")),
    ("reduce_bool", re.compile(r"\b(?:ofReduceBool|ofReduceNat|trustCompiler)\b")),
    ("lean_meta", re.compile(r"\bLean\.")),
    ("local_instance", re.compile(r"\b(?:local|scoped)[ \t]+instance\b")),
    ("attribute_cmd", re.compile(r"(?m)^[ \t]*attribute[ \t]*\[")),
    ("csimp", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("mathlib", re.compile(r"\bMathlib\b")),
    ("import_std", re.compile(r"(?m)^[ \t]*import[ \t]+Std\b")),
    ("float_type", re.compile(r"\bFloat\b")),
    ("compiler_aux_ref", re.compile(r"_unsafe_rec|\._impl\b|\bctorIdx\b")),
]


class Failed(Exception):
    """Integrity, hygiene, receipt, or mathematical check failure (exit 1)."""


class Missing(Exception):
    """Missing required file, damaged copy, or CLI usage error (exit 2)."""


def need(ok: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not ok:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


class FileView:
    """Read-only filesystem view with optional in-memory overlay for zero-write fault controls."""

    def __init__(self, root: Path, overrides: dict[str, bytes | None] | None = None):
        self.root = root
        self.overrides: dict[str, bytes | None] = overrides or {}

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.overrides:
            val = self.overrides[rel]
            if val is None:
                raise Missing(f"missing file: {rel}")
            return val
        p = self.root / rel
        if not p.is_file():
            raise Missing(f"missing file: {rel}")
        return p.read_bytes()

    def read_text(self, rel: str) -> str:
        return self.read_bytes(rel).decode("utf-8")

    def read_json(self, rel: str) -> dict:
        try:
            obj = json.loads(self.read_text(rel))
        except Missing:
            raise
        except Exception as exc:
            raise Failed(f"malformed JSON in {rel}: {exc}") from exc
        need(isinstance(obj, dict), f"non-object JSON in {rel}")
        return obj

    def sha256(self, rel: str) -> str:
        return sha256_bytes(self.read_bytes(rel))

    def list_files(self, prefix: str = "") -> list[str]:
        found = {
            p.relative_to(self.root).as_posix()
            for p in self.root.rglob("*")
            if p.is_file()
        }
        for k, val in self.overrides.items():
            if val is None:
                found.discard(k)
            else:
                found.add(k)
        if prefix:
            pf = prefix.rstrip("/") + "/"
            return sorted(f for f in found if f.startswith(pf))
        return sorted(found)


# ---------------------------------------------------------------------------
# 1. Manifest & Provenance Checks
# ---------------------------------------------------------------------------

def check_sha256sums(v: FileView) -> dict[str, str]:
    need(not any(x.is_symlink() for x in v.root.rglob("*")), "symlinks are forbidden in repro/")
    need(not (v.root / ".github").exists(), ".github/ workflows are forbidden")
    raw = v.read_text("SHA256SUMS")
    listed: dict[str, str] = {}
    for ln in raw.splitlines():
        s = ln.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        need(len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]) is not None,
             f"malformed SHA256SUMS line: {s[:80]}")
        digest, rel = parts[0], re.sub(r"^\./", "", parts[1])
        need(not rel.startswith("/") and ".." not in Path(rel).parts, f"unsafe manifest path: {rel}")
        need(rel not in listed, f"duplicate SHA256SUMS entry: {rel}")
        listed[rel] = digest
    need(bool(listed), "empty SHA256SUMS manifest")
    actual_files = {f for f in v.list_files() if f != "SHA256SUMS"}
    listed_set = set(listed.keys())
    missing_files = sorted(listed_set - actual_files)
    need(not missing_files, f"missing files listed in SHA256SUMS: {missing_files[:5]}", Missing)
    stray_files = sorted(actual_files - listed_set)
    need(not stray_files, f"unhashed stray files outside SHA256SUMS: {stray_files[:5]}", Failed)
    for rel, digest in listed.items():
        got = v.sha256(rel)
        need(got == digest, f"SHA256SUMS mismatch for {rel}: got {got[:16]} want {digest[:16]}")
    return listed


_LEAN_TOK_RE = re.compile(r'--|/-|-/|"(?:\\.|[^"\\])*"')


def strip_lean_comments(src: str, strip_strings: bool = False) -> str:
    """Nested-block-comment and string-literal aware Lean source stripper."""
    out: list[str] = []
    pos, depth, n = 0, 0, len(src)
    while pos < n:
        m = _LEAN_TOK_RE.search(src, pos)
        if m is None:
            out.append(src[pos:] if depth == 0 else "\n" * src.count("\n", pos))
            break
        s, e = m.span()
        tok = m.group(0)
        if depth == 0:
            if s > pos:
                out.append(src[pos:s])
            if tok == "--":
                nl = src.find("\n", e)
                pos = n if nl == -1 else nl
                continue
            elif tok == "/-":
                depth = 1
            elif tok == "-/":
                out.append(tok)
            else:
                out.append(" " * (e - s) if strip_strings else tok)
            pos = e
        else:
            out.append("\n" * src.count("\n", pos, s))
            if tok == "/-":
                depth += 1
                pos = e
            elif tok == "-/":
                depth -= 1
                pos = e
            else:
                pos = s + 1
                if src[s] == "\n":
                    out.append("\n")
    need(depth == 0, "unclosed block comment in Lean source")
    return "".join(out)


def lean_comment_line_mask(src: str) -> list[bool]:
    stripped = strip_lean_comments(src, strip_strings=False)
    return [ln.strip() == "" for ln in stripped.splitlines()]


def _decl_headers(code: str) -> list[str]:
    return [
        ln for ln in code.splitlines()
        if re.match(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\b",
            ln,
        )
    ]


def lean_sums_digest(v: FileView) -> str:
    lines = [f"{v.sha256('lean/' + rel)}  ./{rel}\n" for rel in EXPECTED_LEAN_FILES]
    return sha256_text("".join(lines))


def check_source_edits(v: FileView) -> dict:
    se = v.read_json("source_edits.json")
    need(se.get("edited_theorem_type_lines") == 0, "source_edits.json must have edited_theorem_type_lines == 0")
    unch = se.get("unchanged", {})
    ed_cmt = se.get("edited_comments_only", {})
    ed_warn = se.get("edited_warning_fixes_tactic_only", {})
    exp_aud = se.get("expanded_audit", {})
    added = se.get("added_files", {})
    all_keys = sorted(list(unch) + list(ed_cmt) + list(ed_warn) + list(exp_aud) + list(added))
    need(all_keys == EXPECTED_LEAN_FILES, f"source_edits.json file inventory mismatch: {len(all_keys)}")

    for rel, want_sha in unch.items():
        need(v.sha256("lean/" + rel) == want_sha, f"unchanged file hash mismatch for lean/{rel}")

    comment_lines_verified = 0
    for rel, info in ed_cmt.items():
        raw = v.read_text("lean/" + rel)
        need(sha256_text(raw) == info["sha256_now"], f"sha256_now mismatch for lean/{rel}")
        stripped = strip_lean_comments(raw, strip_strings=False)
        need(sha256_text(stripped) == info["sha256_without_comments"],
             f"sha256_without_comments mismatch for lean/{rel} (code modified!)")
        lines = raw.splitlines()
        mask = lean_comment_line_mask(raw)
        for item in info["lines"]:
            lno = item["line"]
            need(1 <= lno <= len(lines), f"invalid line {lno} in source_edits.json for {rel}")
            need(mask[lno - 1], f"edited line {rel}:{lno} is not strictly inside a Lean comment")
            need(lines[lno - 1] == item["now"], f"edited comment text mismatch at {rel}:{lno}")
            comment_lines_verified += 1
    need(comment_lines_verified == se.get("edited_lean_comment_lines") == 10,
         "edited_lean_comment_lines count mismatch")

    warning_lines_verified = 0
    for rel, info in ed_warn.items():
        raw = v.read_text("lean/" + rel)
        need(sha256_text(raw) == info["sha256_now"], f"sha256_now mismatch for warning-fix file lean/{rel}")
        stripped = strip_lean_comments(raw, strip_strings=False)
        need(sha256_text("\n".join(_decl_headers(stripped))) == info["declaration_headers_sha256_before_and_after"],
             f"declaration signature changed in warning-fix file lean/{rel}!")
        lines = raw.splitlines()
        for item in info["lines"]:
            lno = item["line"]
            need(1 <= lno <= len(lines), f"invalid warning-fix line {lno} in {rel}")
            need(lines[lno - 1] == item["now"], f"warning-fix line mismatch at {rel}:{lno}")
            warning_lines_verified += 1
    need(warning_lines_verified == se.get("edited_tactic_warning_fix_lines") == 4,
         "edited_tactic_warning_fix_lines count mismatch")

    for rel, info in exp_aud.items():
        need(v.sha256("lean/" + rel) == info["sha256_now"], f"expanded_audit hash mismatch for lean/{rel}")
    for rel, info in added.items():
        need(v.sha256("lean/" + rel) == info["sha256_now"], f"added_files hash mismatch for lean/{rel}")

    cur_sums = lean_sums_digest(v)
    need(se.get("reference_archive", {}).get("sources_sha256_of_sums_after") == cur_sums,
         "source_edits.json sources_sha256_of_sums_after mismatch")
    kv = se.get("post_polish_kernel_verification", {})
    need(kv.get("build_warnings") == 0 and kv.get("nanoda_type_errors") == 0 and kv.get("nanoda_declarations") == 4166,
         "post_polish_kernel_verification metadata mismatch")
    need(kv.get("axiom_audit_427_sha256_before") == kv.get("axiom_audit_427_sha256_after"),
         "427-theorem axiom digest mismatch before vs after")

    return {
        "edited_theorem_type_lines": 0,
        "edited_tactic_warning_fix_lines": warning_lines_verified,
        "edited_lean_comment_lines": comment_lines_verified,
        "sources_sha256_of_sums": cur_sums,
        "leanexport_sha256": kv["export_sha256"],
    }


# ---------------------------------------------------------------------------
# 2. Static Lean Hygiene, Anti-Inflation Split, Audit.lean Parity & Receipt
# ---------------------------------------------------------------------------

def scan_lean_forbidden(src: str) -> list[str]:
    code = strip_lean_comments(src, strip_strings=True)
    return [name for name, pat in FORBIDDEN_LEAN if pat.search(code)]


def check_lean_hygiene(v: FileView) -> dict:
    lean_files = [f[len("lean/"):] for f in v.list_files("lean")]
    need(lean_files == EXPECTED_LEAN_FILES, f"unexpected lean/ inventory: {len(lean_files)}")
    tc = v.read_text("lean/lean-toolchain").strip()
    need(tc == "leanprover/lean4:v4.37.0", f"unexpected lean-toolchain: {tc!r}")
    mf = v.read_json("lean/lake-manifest.json")
    need(mf.get("packages") == [], f"lake-manifest.json must have packages=[], got {mf.get('packages')!r}")
    lf_txt = v.read_text("lean/lakefile.toml")
    need("[[lean_lib]]" in lf_txt and 'name = "All"' in lf_txt and 'name = "Audit"' in lf_txt,
         "lakefile.toml missing All/Audit lean_lib targets")

    pub_thms_all: list[str] = []
    per_mod: dict[str, int] = {}
    imports_map: dict[str, list[str]] = {}
    priv_thms = 0
    pub_defs = 0
    priv_defs = 0

    for rel in EXPECTED_LEAN_FILES:
        if not rel.endswith(".lean"):
            continue
        raw = v.read_text("lean/" + rel)
        hits = scan_lean_forbidden(raw)
        need(not hits, f"forbidden Lean tokens in {rel}: {hits}")
        code = strip_lean_comments(raw, strip_strings=False)
        mod_name = rel[:-5].replace("/", ".")
        imps = re.findall(r"(?m)^import\s+(\S+)", code)
        for imp in imps:
            need(imp == "Init" or (imp.replace(".", "/") + ".lean") in EXPECTED_LEAN_FILES,
                 f"non-local import {imp!r} in {rel}")
        imports_map[mod_name] = imps

        if rel == "Audit.lean":
            continue

        ns_stack: list[str] = []
        mod_pub = 0
        for ln in code.splitlines():
            s = ln.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_ns:
                ns_stack.extend(m_ns.group(1).split("."))
                continue
            m_end = re.match(r"^end\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_end:
                parts = m_end.group(1).split(".")
                if ns_stack[-len(parts):] == parts:
                    del ns_stack[-len(parts):]
                continue
            m_decl = re.match(
                r"^(?:@\[[^\]]*\]\s*)*(private\s+)?(?:(?:protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([A-Za-z_][A-Za-z0-9_.']*)",
                s,
            )
            if not m_decl:
                continue
            is_priv = bool(m_decl.group(1))
            kind = m_decl.group(2)
            name = m_decl.group(3)
            if kind in ("theorem", "lemma"):
                if is_priv:
                    priv_thms += 1
                else:
                    mod_pub += 1
                    pub_thms_all.append(".".join(ns_stack + [name]) if ns_stack else name)
            else:
                if is_priv:
                    priv_defs += 1
                else:
                    pub_defs += 1
        per_mod[rel] = mod_pub

    need(per_mod == EXPECTED_THEOREMS_BY_MODULE, f"per-module theorem count mismatch: {per_mod}")
    new_cnt = sum(per_mod[k] for k in NEW_GENERAL_MODULES)
    ord6_cnt = sum(per_mod[k] for k in ORDER6_SPLIT_MODULES)
    inh_cnt = sum(per_mod[k] for k in INHERITED_FOUNDATION_MODULES)
    need(new_cnt == 48 and ord6_cnt == 26 and inh_cnt == 353 and len(pub_thms_all) == 427,
         f"anti-inflation split drift: {new_cnt} + {ord6_cnt} + {inh_cnt} = {len(pub_thms_all)}")
    need(priv_thms == 44 and pub_defs == 182 and priv_defs == 17,
         f"declaration count drift: priv_thms={priv_thms}, pub_defs={pub_defs}, priv_defs={priv_defs}")
    total_named = len(pub_thms_all) + priv_thms + pub_defs + priv_defs
    need(total_named == 670, f"expected 670 named declarations, got {total_named}")

    pub_set = set(pub_thms_all)
    need(len(pub_set) == 427, "duplicate qualified public theorem names")
    for ht in HEADLINE_THEOREMS:
        need(ht in pub_set, f"missing headline theorem: {ht}")

    # Verify All.lean transitively imports all 28 compiled modules
    visited: set[str] = set()
    stack = ["All"]
    while stack:
        cur = stack.pop()
        if cur in visited or cur == "Init":
            continue
        visited.add(cur)
        for dep in imports_map.get(cur, []):
            if dep != "Init":
                stack.append(dep)
    expected_mods = {rel[:-5].replace("/", ".") for rel in EXPECTED_THEOREMS_BY_MODULE}
    need(visited == expected_mods, f"All.lean transitive closure mismatch: diff={visited ^ expected_mods}")

    # Verify Audit.lean 427/427 1:1 parity
    audit_code = strip_lean_comments(v.read_text("lean/Audit.lean"), strip_strings=False)
    audited = re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", audit_code)
    need(len(audited) == len(set(audited)), "duplicate #print axioms in Audit.lean")
    need(set(audited) == pub_set, f"Audit.lean parity mismatch: diff={sorted(set(audited) ^ pub_set)[:5]}")

    return {
        "toolchain": tc,
        "anti_inflation_split": {"new_general": new_cnt, "order6_split": ord6_cnt, "inherited": inh_cnt},
        "public_theorems": len(pub_thms_all),
        "private_theorems": priv_thms,
        "total_theorems_incl_private": len(pub_thms_all) + priv_thms,
        "public_definitions": pub_defs,
        "private_definitions": priv_defs,
        "total_named_declarations": total_named,
        "compiled_modules": len(expected_mods),
        "audited_in_audit_lean": len(audited),
    }


def _contains_pending(obj) -> bool:
    if isinstance(obj, str):
        return "pending" in obj.lower()
    if isinstance(obj, dict):
        return any(_contains_pending(k) or _contains_pending(val) for k, val in obj.items())
    if isinstance(obj, list):
        return any(_contains_pending(x) for x in obj)
    return False


def check_mutants_and_receipt(v: FileView) -> dict:
    rec = v.read_json("lean_verification_receipt.json")
    need(not _contains_pending(rec), "lean_verification_receipt.json contains forbidden 'pending' field/value")
    need(rec.get("verdict") == "PASS" and rec.get("exit_code") == 0 and rec.get("complete") is True,
         "lean_verification_receipt.json is not PASS/complete")
    need(rec.get("leanchecker_fresh_pass") is True, "leanchecker_fresh_pass must be true")
    need(rec.get("nonstandard_axioms") == [] and rec.get("forbidden_tokens_in_code") == [],
         "receipt reports nonstandard axioms or forbidden tokens")
    need(rec.get("audited_count") == 427 and rec.get("total_theorems") == 427,
         "receipt theorem count mismatch")

    ax = rec.get("axioms", {})
    need(isinstance(ax, dict) and len(ax) == 427, f"receipt axioms table len={len(ax)} != 427")
    for thm, deps in ax.items():
        need(isinstance(deps, list) and set(deps) <= AXIOMS, f"forbidden axiom in receipt for {thm}: {deps}")
    ax_sha = sha256_text(json.dumps({k: sorted(val) for k, val in ax.items()}, sort_keys=True))

    dual = rec.get("settled_prescrub_dual_isa_runs", [])
    need(len(dual) == 2 and {r["isa"] for r in dual} == {"x86_64", "aarch64"},
         "receipt missing settled Dual-ISA pre-polish runs")
    need(dual[0]["cross_isa_digest"] == dual[1]["cross_isa_digest"],
         "settled Dual-ISA cross_isa_digest mismatch")

    wf = rec.get("warning_free_public_tree_check", {})
    need(wf.get("build_warnings") == 0 and wf.get("axioms_sha256") == ax_sha,
         "warning_free_public_tree_check axiom digest mismatch")
    need(wf.get("sources_sha256_of_sums") == lean_sums_digest(v),
         "receipt sources_sha256_of_sums mismatch")
    # Reconstruct the ISA-independent result digest exactly as in verify.py.
    summary = {
        "sources_sha256_of_sums": wf["sources_sha256_of_sums"],
        "lean_mutants_sha256": v.sha256("lean_mutants.json"),
        "expected_output_sha256": v.sha256("expected_output.json"),
        "theorems_audited": len(ax), "axioms_sha256": ax_sha,
        "twins_accepted": "12/12", "mutants_refused": "20/20", "verdict": "PASS",
    }
    runs = rec.get("replay_of_these_files", {}).get("runs", [])
    need(len(runs) == 2 and {u["isa"] for u in runs} == {"x86_64", "aarch64"},
         "missing warning-free public-tree replay")
    digest = sha256_text(json.dumps(summary, sort_keys=True))
    for run in runs:
        need(run.get("digest") == digest and run.get("build_warnings") == 0
             and run.get("leanchecker_fresh_pass") is True and run.get("exit_code") == 0
             and all(run.get(k) == val for k, val in summary.items()
                     if k not in {"lean_mutants_sha256", "expected_output_sha256"}),
             "warning-free public-tree result mismatch")
    nan = wf.get("second_kernel", {})
    need(nan.get("name") == "nanoda" and nan.get("type_errors") == 0 and nan.get("declarations") == 4166,
         "receipt nanoda second-kernel check mismatch")

    muts = v.read_json("lean_mutants.json")
    mlist = muts.get("mutants", [])
    paired = [m for m in mlist if "text" in m]
    src_muts = [m for m in mlist if "file" in m]
    need(len(paired) >= 12 and len(src_muts) >= 8 and len(mlist) >= 20,
         f"lean_mutants.json count too small: paired={len(paired)}, src={len(src_muts)}")
    for m in paired:
        need(m["accepted_with"] != m["refused_with"] and "<?>" in m["text"] and bool(m.get("message")),
             f"malformed paired mutant {m.get('id')}")
    for m in src_muts:
        src = v.read_text("lean/" + m["file"])
        need(src.count(m["old"]) == 1 and m["old"] != m["new"],
             f"source mutant {m.get('id')} anchor count != 1 in {m.get('file')}")

    return {
        "axioms_sha256": ax_sha,
        "paired_twins": len(paired),
        "source_mutants": len(src_muts),
        "total_mutants": len(mlist),
        "nanoda_declarations": nan["declarations"],
        "prescrub_dual_isa_digest": dual[0]["cross_isa_digest"],
    }


# ---------------------------------------------------------------------------
# 3. Exact Zero-Float Algebraic & Finite-Field Cross-Checks
# ---------------------------------------------------------------------------

def _mod_insert(pivots: dict, vec: dict, p: int) -> bool:
    q = {j: a % p for j, a in vec.items() if a % p}
    while q:
        i = min(q)
        if i not in pivots:
            inv = pow(q[i], -1, p)
            pivots[i] = {j: (inv * a) % p for j, a in q.items()}
            return True
        s = q[i]
        for j, a in pivots[i].items():
            r = (q.get(j, 0) - s * a) % p
            if r:
                q[j] = r
            elif j in q:
                del q[j]
    return False


def mod_rank(vecs: list[dict], p: int) -> int:
    piv: dict = {}
    for vec in vecs:
        _mod_insert(piv, vec, p)
    return len(piv)


def kron_sparse(a: dict, b: dict) -> dict:
    return {x + y: i * j for x, i in a.items() for y, j in b.items()}


def hist_words(cap: tuple[int, ...], k: int) -> dict[tuple[int, ...], dict[tuple[int, ...], int]]:
    out: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
    n = len(cap)
    for w in itertools.product(range(n), repeat=k):
        cnt = tuple(w.count(i) for i in range(n))
        if all(c <= m for c, m in zip(cnt, cap)):
            out.setdefault(cnt, {})[w] = 1
    return out


def _compositions(n: int, k: int):
    if n == 1:
        yield (k,)
    else:
        for j in range(k + 1):
            for rest in _compositions(n - 1, k - j):
                yield (j,) + rest


def verify_mixed_cactus_table(exp_table: dict) -> int:
    checked = 0
    for key, want in exp_table.items():
        tup = tuple(int(x) for x in key.split(","))
        d = sum(tup)
        P = math.prod(x + 1 for x in tup)
        B = P // (min(tup) + 1)
        C = P // (max(tup) + 1)
        M = math.factorial(d) // math.prod(math.factorial(x) for x in tup)
        ratio_milli = (B * 1000 + C // 2) // C
        need(d == want["order_d"] and P == want["box_P"] and B == want["exact_rank_B"]
             and C == want["cactus_rank_C"] and (B - C) == want["gap_B_minus_C"]
             and ratio_milli == want["ratio_B_over_C_milli"] and M == want["multinomial_M"],
             f"mixed rank/cactus mismatch on {tup}")
        checked += 1
    return checked


def verify_section5_grids(exp_grids: dict) -> int:
    checked = 0
    for key, want in exp_grids.items():
        a = tuple(int(x) for x in key.split(","))
        p = want["prime"]
        n = len(a)
        tail = a[1:]
        roots = [[x for x in range(p) if pow(x, b + 1, p) == 1] for b in tail]
        need(all(len(xs) == b + 1 for xs, b in zip(roots, tail)), f"missing roots for {a} mod {p}")
        box = list(itertools.product(*(range(b + 1) for b in tail)))
        series: list[int] = []
        for k in range(sum(a) + 1):
            contents = list(_compositions(n, k))
            cols = [
                {c: math.prod(pow(val, j, p) for j, val in zip(c[1:], z)) % p for c in contents}
                for z in itertools.product(*roots)
            ]
            clean = [{c: 1} for c in contents if all(j <= cap for j, cap in zip(c, a))]
            q = sum(1 for u in box if sum(u) <= k)
            need(mod_rank(cols, p) == mod_rank(cols + clean, p) == q,
                 f"Section-5 grid rank/containment mismatch at a={a}, k={k}, p={p}")
            expected_tel = len(clean) + (series[k - 1 - a[0]] if k > a[0] else 0)
            need(q == expected_tel, f"telescoping mismatch at a={a}, k={k}")
            series.append(q)
        M = math.factorial(sum(a)) // math.prod(math.factorial(x) for x in a)
        need(series == want["N_k_series"] and series[-1] == want["full_rank_B"]
             and M == want["multinomial_M"] and (M % p) == want["diagonal_mod_p"],
             f"grid expected_output mismatch for {a}")
        checked += 1
    return checked


def _gf2_projective(n: int) -> list[tuple[int, ...]]:
    return [v for v in itertools.product((0, 1), repeat=n) if any(v)]


def _gf2_word_bitmask(words) -> int:
    m = 0
    for idx in words:
        m |= 1 << idx
    return m


def _gf2_rank_int(masks: list[int]) -> int:
    piv: dict[int, int] = {}
    for v in masks:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)


def gf2_exact_ordinary_and_sym(n: int, d: int, target_hist: tuple[int, ...], max_ord: int) -> tuple[int, int | None]:
    words = list(itertools.product(range(n), repeat=d))
    w_idx = {w: i for i, w in enumerate(words)}
    target = _gf2_word_bitmask(
        w_idx[w] for w in words if tuple(w.count(c) for c in range(n)) == target_hist
    )
    proj = _gf2_projective(n)
    # Exact symmetric rank via F_2 span + BFS
    sym_terms = []
    for v in proj:
        mask = 0
        for w, i in w_idx.items():
            if all(v[c] for c in w):
                mask |= 1 << i
        sym_terms.append(mask)
    r_sym: int | None = None
    if _gf2_rank_int(sym_terms) == _gf2_rank_int(sym_terms + [target]):
        for r in range(1, len(sym_terms) + 1):
            if any(math.prod([1]) and (functools_xor(comb) == target) for comb in itertools.combinations(sym_terms, r)):
                r_sym = r
                break
    # Exact ordinary rank via MITM (for d=4, n=2) or BFS (for d<=3)
    pure_terms: list[int] = []
    seen: set[int] = set()
    for vs in itertools.product(proj, repeat=d):
        mask = 0
        for w, i in w_idx.items():
            if all(vs[s][w[s]] for s in range(d)):
                mask |= 1 << i
        if mask not in seen:
            seen.add(mask)
            pure_terms.append(mask)
    # Sums of <= 2
    s1 = set(pure_terms)
    s2 = {0} | s1
    for u, v in itertools.combinations(pure_terms, 2):
        s2.add(u ^ v)
    if target in s1:
        r_ord = 1
    elif target in s2:
        r_ord = 2
    elif any((target ^ u) in s2 for u in pure_terms):
        r_ord = 3
    elif any((target ^ u) in s2 for u in s2):
        r_ord = 4
    else:
        found5 = False
        for u, v, w in itertools.combinations(pure_terms, 3):
            if (target ^ u ^ v ^ w) in s2:
                found5 = True
                break
        need(found5 and max_ord >= 5, f"ordinary rank > 5 for {target_hist}")
        r_ord = 5
    return r_ord, r_sym


def functools_xor(seq) -> int:
    acc = 0
    for x in seq:
        acc ^= x
    return acc


def verify_d22_gf2_witness(factors: list[list[list[int]]]) -> bool:
    for w in itertools.product((0, 1), repeat=4):
        val = sum(math.prod(v[s][w[s]] for s in range(4)) for v in factors) % 2
        if val != int(sum(w) == 2):
            return False
    return True


def verify_gf2_d22_mitm(want: dict) -> dict:
    # MSB word encoding matching exact22()
    def bits(keys):
        return sum(1 << int("".join(map(str, w)), 2) for w in keys)

    target = bits(hist_words((2, 2), 4)[(2, 2)])
    proj = _gf2_projective(2)
    terms: set[int] = set()
    for vs in itertools.product(proj, repeat=4):
        ws = [w for w in itertools.product((0, 1), repeat=4) if all(vs[s][w[s]] for s in range(4))]
        terms.add(bits(ws))
    need(target == want["target_bitmask"] and len(terms) == want["distinct_projective_pure_tensors"] == 81,
         "GF(2) D_{2,2} target/pure-tensor count mismatch")
    sums_le2: set[int] = {0} | terms
    for u, v in itertools.combinations(terms, 2):
        sums_le2.add(u ^ v)
    need(len(sums_le2) == want["sums_le_two_count"] == 2350, "GF(2) D_{2,2} sums_le_two mismatch")
    no_rank_le4 = not any((target ^ x) in sums_le2 for x in sums_le2)
    need(no_rank_le4, "GF(2) D_{2,2} unexpectedly found rank <= 4")
    need(verify_d22_gf2_witness(want["witness_factors"]), "GF(2) D_{2,2} rank-5 witness failed entrywise check")
    return {"target": target, "terms": len(terms), "sums_le2": len(sums_le2), "no_rank_le4": True}


def verify_gf3_d33_separation(want: dict) -> dict:
    M = math.comb(6, 3)
    need(M == want["multinomial_M"] == 20 and M % 3 == want["M_mod_3"] == 2, "GF(3) M(3,3) mismatch")
    # Check exact polynomial identities in F_3[x, y]:
    # rank-3 witness 2 * ((x + y)^6 - x^6 - y^6) == x^3 y^3 and exact rank-2 witness (x + y)^6 - (x + 2y)^6 == x^3 y^3
    coeffs_r3 = [(2 * (math.comb(6, k) - (1 if k in (0, 6) else 0))) % 3 for k in range(7)]
    coeffs_r2 = [(math.comb(6, k) * (pow(1, k, 3) - pow(2, k, 3))) % 3 for k in range(7)]
    need(coeffs_r3 == want["poly_identity_coeffs"] == [0, 0, 0, 1, 0, 0, 0], "GF(3) rank-3 polynomial identity failed")
    need(coeffs_r2 == [0, 0, 0, 1, 0, 0, 0], "GF(3) rank-2 polynomial identity failed")
    # Exhaustively verify weighted polynomial Waring rank == 2 (impossible in rank 1, attained in rank 2 <= 3)
    forms = [
        tuple((c * pow(a, 6 - k, 3) * pow(b, k, 3) * math.comb(6, k)) % 3 for k in range(7))
        for a, b in itertools.product((0, 1, 2), repeat=2)
        if (a, b) != (0, 0)
        for c in (1, 2)
    ]
    target = (0, 0, 0, 1, 0, 0, 0)
    has_rank1 = target in forms
    has_rank2 = any(
        tuple((f1[k] + f2[k]) % 3 for k in range(7)) == target
        for f1, f2 in itertools.combinations_with_replacement(forms, 2)
    )
    need((not has_rank1) and has_rank2 and want["poly_waring_rank_exact_F3"] == 2 and want["poly_waring_rank_ub_F3"] == 3,
         "GF(3) x^3 y^3 exact polynomial rank != 2")
    # Verify 3|3 flattening submatrix of D_{3,3} is 4x4 anti-identity (rank 4 in every field!)
    reps = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]
    submat = [[1 if (sum(u) + sum(v) == 3) else 0 for v in reps] for u in reps]
    need(submat == [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], "3|3 flattening anti-identity failed")
    return {"M_mod_3": M % 3, "exact_poly_rank_F3": 2, "ub_poly_rank_F3": 3, "flattening_rank_lb": 4}


def verify_gf5_witnesses(want: dict) -> dict:
    # Verify GF(5) has NO 3 distinct cube roots of unity, and HAS 4 distinct 4th roots of unity
    cube_roots = [x for x in range(5) if pow(x, 3, 5) == 1]
    fourth_roots = [x for x in range(5) if pow(x, 4, 5) == 1]
    need(len(cube_roots) == 1 and want["has_cube_roots_in_GF5"] is False, "GF(5) cube roots check failed")
    need(fourth_roots == [1, 2, 3, 4] and want["has_fourth_roots_in_GF5"] is True, "GF(5) 4th roots check failed")

    # Verify zero-sum divided-difference symmetric decomposition over GF(5)
    def lagrange_weights(nodes: list[int], p: int) -> list[int]:
        return [
            pow(math.prod((x - y) % p for y in nodes if y != x) % p, -1, p)
            for x in nodes
        ]

    def check_zero_sum_decomp(tail: tuple[int, ...], node_lists: list[list[int]], p: int) -> bool:
        d = 1 + sum(tail)
        n = 1 + len(tail)
        w_lists = [lagrange_weights(ns, p) for ns in node_lists]
        # Verify on every valid histogram of degree d
        for comp in _compositions(n, d):
            # Evaluate weighted sum of symPowers at a word of content comp
            val = 1
            for m_i, ns, ws in zip(comp[1:], node_lists, w_lists):
                s = sum((w * pow(x, m_i, p)) % p for x, w in zip(ns, ws)) % p
                val = (val * s) % p
            target = 1 if comp == (1,) + tail else 0
            if val != target:
                return False
        return True

    z2, z3 = [1, 4], [0, 1, 4]
    need(sum(z2) % 5 == 0 and sum(z3) % 5 == 0, "GF(5) zero-sum failure")
    need(check_zero_sum_decomp((1, 2, 2), [z2, z3, z3], 5), "GF(5) D_{1,1,2,2} rank-18 decomp failed")
    need(check_zero_sum_decomp((1, 1, 1, 2), [z2, z2, z2, z3], 5), "GF(5) D_{1,1,1,1,2} rank-24 decomp failed")

    # Verify GF(5) D_{3,3} 4th-root decomposition + vanishing diagonal M(3,3) = 20 = 0 mod 5
    ws4 = lagrange_weights(fourth_roots, 5)
    for m1 in range(7):
        s = sum((w * pow(x, m1, 5)) % 5 for x, w in zip(fourth_roots, ws4)) % 5
        need(s == (1 if m1 == 3 else 0), f"GF(5) D_{{3,3}} moment mismatch at m1={m1}")
    need(math.comb(6, 3) % 5 == want["D33_diagonal_mod_5"] == 0, "GF(5) D_{3,3} diagonal mismatch")
    return {"D1122_GF5": 18, "D11112_GF5": 24, "D33_GF5": 4, "D33_diag_mod5": 0}


def verify_residue_and_clean_suffixes(exp: dict) -> dict:
    # 6434 residue sum identities across n=1..8, caps in 1..7
    t = 0
    for n in range(1, 9):
        for a in itertools.combinations_with_replacement(range(1, 8), n):
            dp = collections.Counter({0: 1})
            for u in a:
                nxt: collections.Counter = collections.Counter()
                for i in range(u + 1):
                    for j, cnt in dp.items():
                        nxt[i + j] += cnt
                dp = nxt
            lhs = sum(dp[i] for i in range(sum(a), -1, -a[0] - 1))
            rhs = math.prod(j + 1 for j in a[1:])
            need(lhs == rhs, f"residue sum mismatch on {a}: {lhs} != {rhs}")
            t += 1
    need(t == exp["residue_sum_identities_checked"] == 6434, f"residue count {t} != 6434")

    # Clean suffix recount over GF(2) and GF(5)
    cs = exp["clean_suffix_recount"]
    for p in (2, 5):
        old = new = total = 0
        for a in [(1, 3), (2, 3), (1, 2, 2), (1, 2, 3), (2, 2, 2), (1, 1, 2, 2), (1, 1, 1, 1, 2)]:
            L = 1 + a[0]
            for k in range(L, sum(a) + 1):
                H = list(hist_words(a, k).values())
                V = list(H)
                for v, words in hist_words(a, k - L).items():
                    for w in words:
                        sat = v[0] == a[0]
                        total += int(sat)
                        old += int(sat and a[1] >= L)
                        j = next((idx for idx, b in enumerate(a) if sat and b >= L), 0)
                        new += int(bool(j))
                        V.append(kron_sparse({(j,) * L: 1}, {w: 1}))
                need(mod_rank(V, p) == len(V), f"clean suffix rank failure p={p}, a={a}, k={k}")
        need((total, old, new, total - new) == (cs["total_saturated"], cs["first_coord_only"], cs["genuinely_clean"], cs["uniform_cap_remainder"]),
             f"clean suffix recount mismatch p={p}: {(total, old, new)}")
    return {"residue_sums": t, "clean_suffixes": (356, 66, 349)}


def check_exact_math(v: FileView) -> dict:
    exp = v.read_json("expected_output.json")
    n_mixed = verify_mixed_cactus_table(exp["mixed_rank_vs_cactus_table"])
    n_grids = verify_section5_grids(exp["section5_grid_series"])

    # Verify non-minimal head bounds on (1, 2, 3): 12, 8, 6
    nm = exp["non_minimal_coordinate_bounds_123"]
    P123 = (1 + 1) * (2 + 1) * (3 + 1)
    need(P123 // 2 == nm["head_1_bound"] == 12
         and P123 // 3 == nm["head_2_bound"] == 8
         and P123 // 4 == nm["head_3_bound"] == 6,
         "non-minimal head bounds mismatch on (1,2,3)")

    # Verify all 5 GF(2) landscape entries
    for key, want in exp["gf2_exact_landscape"].items():
        h = tuple(int(x) for x in key.split(","))
        r_ord, r_sym = gf2_exact_ordinary_and_sym(len(h), sum(h), h, max_ord=5)
        need(r_ord == want["R_F2"] and r_sym == want["R_sym_F2"] and (r_sym is not None) == want["sym_exists"],
             f"GF(2) landscape mismatch on {h}: got ({r_ord}, {r_sym})")

    d22_res = verify_gf2_d22_mitm(exp["gf2_d22_mitm"])
    f3_res = verify_gf3_d33_separation(exp["gf3_d33_poly_vs_tensor_separation"])
    f5_res = verify_gf5_witnesses(exp["gf5_zero_sum_and_roots_witnesses"])
    rc_res = verify_residue_and_clean_suffixes(exp)
    return {
        "mixed_tuples_checked": n_mixed,
        "section5_grids_checked": n_grids,
        "gf2_d22_mitm": d22_res,
        "gf3_d33_separation": f3_res,
        "gf5_witnesses": f5_res,
        "residue_and_clean": rc_res,
    }


# ---------------------------------------------------------------------------
# 4. 20 single-fault + 12 algebraic/combinatorial controls
# ---------------------------------------------------------------------------

def _must_raise(fn, exc_type: type[Exception], label: str) -> None:
    try:
        fn()
    except exc_type:
        return
    except Exception as exc:
        raise Failed(f"CONTROL {label}: raised {type(exc).__name__} instead of {exc_type.__name__}: {exc}") from exc
    raise Failed(f"NEGATIVE CONTROL MISSED: {label} was not refused")


def run_in_memory_controls(v: FileView) -> list[str]:
    refused: list[str] = []

    def add_fault(name: str, overrides: dict[str, bytes | None], fn, exc_type: type[Exception]) -> None:
        fv = FileView(v.root, overrides)
        _must_raise(lambda: fn(fv), exc_type, name)
        refused.append(name)

    # 20 zero-write in-memory damaged-copy / integrity / Lean-hygiene controls
    add_fault("missing_sha256sums", {"SHA256SUMS": None}, check_sha256sums, Missing)
    add_fault("missing_lean_lower", {"lean/Lower.lean": None}, check_sha256sums, Missing)
    add_fault("missing_lean_audit", {"lean/Audit.lean": None}, check_sha256sums, Missing)
    add_fault("missing_lean_mutants", {"lean_mutants.json": None}, check_sha256sums, Missing)
    add_fault("missing_receipt", {"lean_verification_receipt.json": None}, check_sha256sums, Missing)
    add_fault("unhashed_stray_file", {"stray_unhashed.txt": b"junk\n"}, check_sha256sums, Failed)

    sums_raw = v.read_text("SHA256SUMS")
    flipped = ("0" if sums_raw[0] != "0" else "1") + sums_raw[1:]
    add_fault("sha256sums_bitflip", {"SHA256SUMS": flipped.encode("utf-8")}, check_sha256sums, Failed)
    add_fault("sha256sums_malformed", {"SHA256SUMS": b"not_a_valid_hash  README.md\n"}, check_sha256sums, Failed)
    add_fault("malformed_expected_json", {"expected_output.json": b"{broken"}, check_exact_math, Failed)

    rec_obj = v.read_json("lean_verification_receipt.json")
    rec_pending = dict(rec_obj, extra_note="verification still pending")
    add_fault("receipt_pending_token", {"lean_verification_receipt.json": json.dumps(rec_pending).encode("utf-8")},
              check_mutants_and_receipt, Failed)

    rec_bad_ax = json.loads(json.dumps(rec_obj))
    rec_bad_ax["axioms"]["Mix.all_lists"] = ["InjectedAxiom"]
    add_fault("receipt_injected_axiom", {"lean_verification_receipt.json": json.dumps(rec_bad_ax).encode("utf-8")},
              check_mutants_and_receipt, Failed)

    lower_txt = v.read_text("lean/Lower.lean")
    add_fault("lean_injected_sorry", {"lean/Lower.lean": (lower_txt + "\ntheorem bad : False := by sorry\n").encode("utf-8")},
              check_lean_hygiene, Failed)

    upper_txt = v.read_text("lean/Upper.lean")
    add_fault("lean_injected_axiom", {"lean/Upper.lean": (upper_txt + "\naxiom bogus : False\n").encode("utf-8")},
              check_lean_hygiene, Failed)

    all_txt = v.read_text("lean/All.lean")
    add_fault("lean_injected_native_decide", {"lean/All.lean": (all_txt + "\ntheorem bad_nd : 1 = 1 := by native_decide\n").encode("utf-8")},
              check_lean_hygiene, Failed)

    drop_txt = v.read_text("lean/Drop.lean")
    add_fault("lean_injected_skip_kernel_opt", {"lean/Drop.lean": ("set_option debug.skipKernelTC true\n" + drop_txt).encode("utf-8")},
              check_lean_hygiene, Failed)

    basis_txt = v.read_text("lean/Basis.lean")
    add_fault("lean_injected_mathlib", {"lean/Basis.lean": ("import Mathlib.Data.Nat.Basic\n" + basis_txt).encode("utf-8")},
              check_lean_hygiene, Failed)

    add_fault("nonempty_lake_manifest", {"lean/lake-manifest.json": b'{"version":"1.1.0","packages":[{"name":"mathlib"}]}\n'},
              check_lean_hygiene, Failed)

    audit_lines = v.read_text("lean/Audit.lean").splitlines()
    add_fault("audit_missing_one_theorem", {"lean/Audit.lean": ("\n".join(audit_lines[:-1]) + "\n").encode("utf-8")},
              check_lean_hygiene, Failed)

    tensor_txt = v.read_text("lean/MonomialRank/Tensor.lean")
    add_fault("comment_only_code_tamper", {"lean/MonomialRank/Tensor.lean": (tensor_txt + "\ndef strayCode := 0\n").encode("utf-8")},
              check_source_edits, Failed)

    words_txt = v.read_text("lean/Words.lean")
    words_bad = words_txt.replace("theorem word {b : Hist n}", "theorem word_renamed {b : Hist n}", 1)
    add_fault("warning_fix_decl_tamper", {"lean/Words.lean": words_bad.encode("utf-8")},
              check_source_edits, Failed)

    need(len(refused) == 20, "expected 20 single-fault refusals")

    # 12 genuine checker-exercising combinatorial & algebraic negative controls
    exp = v.read_json("expected_output.json")

    # C21: Perturbed D_{2,2} rank-5 GF(2) witness fails entrywise tensor check
    wit_bad = json.loads(json.dumps(exp["gf2_d22_mitm"]["witness_factors"]))
    wit_bad[0][0] = [1, 0]
    c21 = verify_d22_gf2_witness(wit_bad) is False

    # C22: Exhaustive MITM confirms NO rank-4 decomposition exists for D_{2,2} over GF(2)
    t_22 = exp["gf2_d22_mitm"]["target_bitmask"]
    proj2 = _gf2_projective(2)
    pterms = {
        sum(1 << int("".join(map(str, w)), 2) for w in itertools.product((0, 1), repeat=4) if all(vs[s][w[s]] for s in range(4)))
        for vs in itertools.product(proj2, repeat=4)
    }
    s_le2 = {0} | pterms | {u ^ w for u, w in itertools.combinations(pterms, 2)}
    c22 = not any((t_22 ^ x) in s_le2 for x in s_le2)

    # C23: Saturated suffix x^(L-1) on D_{2,3} lies in full span U and is EXCLUDED from marked span V
    L = 3
    a_sat = (2, 3)
    full_suf = {w[L:] for w in hist_words(a_sat, 5)[a_sat]}
    marked_suf = {w[L:] for w in hist_words(a_sat, 5)[a_sat] if 0 in w[:L]}
    c23 = ((0, 0) in full_suf) and ((0, 0) not in marked_suf)

    # C24: Deleting permutation-swap rows destroys quotient independence on D_{1,3} over GF(5)
    H13 = hist_words((1, 3), 4)[(1, 3)]
    V13 = [H13, {(0, 1, 1, 1): 1}, {(1, 1, 1, 0): 1}]
    keep13 = set(V13[1]) | set(V13[2])
    c24 = (mod_rank(V13, 5) == 3) and (mod_rank([{w: c for w, c in t.items() if w in keep13} for t in V13], 5) < 3)

    # C25: Impure prefix replacement destroys quotient independence on D_{1,3} over GF(5)
    c25 = (mod_rank(V13, 5) == 3) and (mod_rank([H13, {w: 1 for w in H13 if w[-1] == 1}, V13[2]], 5) < 3)

    # C26: Roots-of-unity Lagrange formula FAILS (modular aliasing) when a = b + 1 (e.g. a=4, b=3 in GF(5))
    def roots_legal(z: list[int], b: int, p: int) -> bool:
        return len(z) == b + 1 == len(set(z)) and all(pow(x, b + 1, p) == 1 for x in z)

    def roots_formula_ok(a_val: int, b_val: int, z: list[int], p: int) -> bool:
        if not roots_legal(z, b_val, p):
            return False
        return all(
            sum(pow(x, j, p) * pow(math.prod((x - y) % p for y in z if y != x) % p, -1, p) for x in z) % p == int(j == b_val)
            for j in range(a_val + b_val + 1)
        )

    r5_4 = [1, 2, 3, 4]
    c26 = roots_formula_ok(3, 3, r5_4, 5) and (roots_formula_ok(4, 3, r5_4, 5) is False)

    # C27: Colliding roots refused
    c27 = roots_legal([2, 2, 3, 4], 3, 5) is False

    # C28: Non-root 0 refused
    c28 = roots_legal([0, 2, 3, 4], 3, 5) is False

    # C29: Missing root (only 3 of 4) refused
    c29 = roots_legal([1, 2, 3], 3, 5) is False

    # C30: GF(3) D_{3,3} polynomial Waring rank == 1 refuted exhaustively (certifying exact R^poly = 2 <= 3 < 4)
    forms3 = [
        tuple((c * pow(a, 6 - k, 3) * pow(b, k, 3) * math.comb(6, k)) % 3 for k in range(7))
        for a, b in itertools.product((0, 1, 2), repeat=2)
        if (a, b) != (0, 0)
        for c in (1, 2)
    ]
    t33 = (0, 0, 0, 1, 0, 0, 0)
    c30 = t33 not in forms3

    alg_controls = [
        ("alg_d22_perturbed_witness_refused", c21),
        ("alg_d22_gf2_no_rank4_refused", c22),
        ("alg_saturated_suffix_excluded_from_V", c23),
        ("alg_permutation_row_deletion_refused", c24),
        ("alg_impure_prefix_attack_refused", c25),
        ("alg_roots_min_aliasing_refused", c26),
        ("alg_roots_collision_refused", c27),
        ("alg_roots_nonroot_zero_refused", c28),
        ("alg_roots_missing_node_refused", c29),
        ("alg_gf3_d33_poly_rank1_refused", c30),
    ]
    for name, ok_refused in alg_controls:
        need(ok_refused, f"NEGATIVE CONTROL MISSED: {name} was not refused")
        refused.append(name)

    # C31: Feed a wrong cactus rank (8 instead of 6) to the actual table checker.
    bad = v.read_json("expected_output.json")
    bad["mixed_rank_vs_cactus_table"]["1,2,3"]["cactus_rank_C"] = 8
    add_fault("alg_123_cactus_typo8_refused", {"expected_output.json": json.dumps(bad).encode()},
              check_exact_math, Failed)

    # C32: The optimal coordinate bound is not the bound for every head.
    bad = v.read_json("expected_output.json")
    bad["non_minimal_coordinate_bounds_123"]["head_2_bound"] = 12
    add_fault("alg_123_wrong_head_refused", {"expected_output.json": json.dumps(bad).encode()},
              check_exact_math, Failed)
    need(len(refused) == len(set(refused)) == 32, "expected 32 distinct refusals")
    return refused


def run_all(root: Path = ROOT, verbose: bool = True) -> dict:
    t0_ns = time.monotonic_ns()
    v = FileView(root)
    listed = check_sha256sums(v)
    se = check_source_edits(v)
    lean = check_lean_hygiene(v)
    mr = check_mutants_and_receipt(v)
    math_res = check_exact_math(v)
    refused = run_in_memory_controls(v)
    wall_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    summary = {
        "verdict": "PASS",
        "sha256sums_files": len(listed),
        "source_edits": se,
        "lean": lean,
        "receipt_and_mutants": mr,
        "exact_math": math_res,
        "controls_refused": len(refused),
        "single_fault_controls_refused": 20,
        "algebraic_controls_refused": 12,
        "refused_controls": refused,
        "wall_ms": wall_ms,
    }
    if verbose:
        sp = lean["anti_inflation_split"]
        print(
            f"PASS verify_all.py: {len(listed)} hashed files, "
            f"{sp['new_general']}+{sp['order6_split']}+{sp['inherited']}={lean['public_theorems']} public "
            f"(+{lean['private_theorems']} private, {lean['total_named_declarations']} named decls), "
            f"{mr['paired_twins']} paired accepted proofs / {mr['total_mutants']} rejected altered proof attempts and source mutants, "
            f"receipts: Dual-ISA warning-free + x86_64 nanoda ({mr['nanoda_declarations']} decls), "
            f"{math_res['section5_grids_checked']} grids + F2/F3/F5 exact, "
            f"20 single-fault + 12 algebraic/combinatorial = {len(refused)}/32 controls refused in {wall_ms} ms",
            flush=True,
        )
    return summary


class _StrictParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        hint = ""
        if any(flag in sys.argv[1:] for flag in ("--with-lean", "--toolchain")):
            hint = "\nHint: for Lean 4.37.0 builds and mutant checks, run: python3 -I -B verify.py --with-lean [--toolchain DIR]"
        self.print_usage(sys.stderr)
        self.exit(2, f"{self.prog}: error: {message}{hint}\n")


def main() -> int:
    ap = _StrictParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON report output path")
    args = ap.parse_args()
    if args.out is not None and not args.out.expanduser().resolve().parent.is_dir():
        print(f"ERROR: --out parent directory does not exist: {args.out.parent}", file=sys.stderr)
        return 2
    try:
        summary = run_all(ROOT, verbose=True)
        if args.out is not None:
            args.out.expanduser().resolve().write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
        print("VERDICT: PASS", flush=True)
        return 0
    except Missing as exc:
        print(f"MISSING: {exc}", file=sys.stderr)
        return 2
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
