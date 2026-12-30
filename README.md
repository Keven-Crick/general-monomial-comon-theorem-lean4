# Exact Tensor Rank and Comon's Equality for General Mixed-Multiplicity Monomials: Arbitrary-Field Lower Bounds and Complex Equality in Pure-Init Lean 4

Keven Crick · Independent Researcher · Version 1.0.0 · 2026-12-30 · Apache-2.0  
Version DOI: [10.5281/zenodo.25774612](https://doi.org/10.5281/zenodo.25774612) · Concept DOI: [10.5281/zenodo.25774611](https://doi.org/10.5281/zenodo.25774611)

[Paper (PDF)](latex/main.pdf) · [Source](latex/main.tex) · [Verification guide](repro/README.md) · [Cite this release](CITATION.cff)

## Theorem-to-file citation map

Cite the version DOI and the qualified name. Links point to declarations, not just imports. [Audit.lean](repro/lean/Audit.lean) lists all 427 public theorems.

| Result | File under `repro/lean/` | Lean declaration |
|---|---|---|
| All-field lower bound | `Lower.lean` | [`Mix.general_monomial_rank_lower_bound`](repro/lean/Lower.lean#L62), [`Mix.cascade`](repro/lean/Lower.lean#L30) |
| Matching upper bound and equality under roots | `Upper.lean` | [`Mix.upper`](repro/lean/Upper.lean#L12), [`Mix.general_monomial_comon_equality`](repro/lean/Upper.lean#L69) |
| Truncation and full list statement | `Counts.lean` | [`Mix.truncation`](repro/lean/Counts.lean#L64), [`Mix.all_lists`](repro/lean/Counts.lean#L73) |
| Numerical ranks | `Numbers.lean` | [`Mix.rank_spec`](repro/lean/Numbers.lean#L60), [`Mix.rank_list`](repro/lean/Numbers.lean#L71), [`Mix.equality_list`](repro/lean/Numbers.lean#L74) |
| Two-span basis | `Basis.lean` | [`Mix.basis`](repro/lean/Basis.lean#L46) |
| Marked slices | `Words.lean` | [`Mix.slice`](repro/lean/Words.lean#L76) |
| Intersection argument | `Drop.lean` | [`Mix.cut`](repro/lean/Drop.lean#L26) |
| Dimension step | `Step.lean` | [`Mix.recurrence`](repro/lean/Step.lean#L44) |
| Multinomial and diagonal identities | `Polynomial.lean` | [`Mix.factorial`](repro/lean/Polynomial.lean#L45), [`Mix.diagonal`](repro/lean/Polynomial.lean#L99) |
| Characteristic zero and rational head one | `All.lean` | [`Mix.nonvanishing`](repro/lean/All.lean#L10), [`Mix.rational_head_one`](repro/lean/All.lean#L19) |
| GF(5) examples | `All.lean` | [`Mix.three_three`](repro/lean/All.lean#L48), [`Mix.one_one_two_two_five`](repro/lean/All.lean#L52), [`Mix.four_ones_two_five`](repro/lean/All.lean#L56) |

## Result and limits

For a monomial of positive degree, discard absent letters and sort the remaining exponents. Multiply one plus each exponent except the smallest. The resulting number is a lower bound on ordinary tensor rank over every field and the exact ordinary and Waring rank over ℂ. For `(1,2,3)` it is 12, twice the complex Segre cactus rank 6. The all-field statement concerns the word-content tensor, not its potentially vanishing polynomial diagonal.

Lean proves equality for ordinary and weighted symmetric ranks under the specified roots hypothesis, with a least positive head. The paper supplies the specialization to ℂ, including absorption of weights, and the intermediate-degree cover upper bound. Equality can fail over small fields. This result concerns monomials, not arbitrary symmetric tensors.

**Original Discovery, Formalization and Independent Verification.** The mixed lower bound addresses Han–Ju–Kim–Kim–Sim (arXiv:2612.34894v1, Remark 4.4) and extends the uniform setting of Liu (hexagon:2611.01113v1). See [attribution](repro/ATTRIBUTION.md) and [bibliography](latex/references.bib) for prior work. The literature check through 2026-12-30 UTC was bounded, not exhaustive. These labels describe the contribution as a whole. Rediscovery + Extension is not the classification of the main theorem. The declaration count below is not a count of discoveries.

**Compounding Leverage:** simultaneous basis deletion preserves the span of both all suffixes and the marked subset. That distinction allows a short cut even when some exponents exceed the chosen head.

## Reproduce

```bash
# From the repository root, verify file contents against the bundled lists
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)
# Python 3.11 or later, standard library only
python3 -I -B repro/verify_all.py
# With Lean 4.37.0 installed locally, also replay the kernel and mutation suite
python3 -I -B repro/verify.py --with-lean
```

Exit codes: `0` pass; `1` integrity, mathematical or verification failure; `2` bad usage, missing required file, missing output directory or unavailable requested toolchain. The fast checker validates the recorded results; it does not run Lean or nanoda. The Lean option uses a temporary build, not the source directory.

- **Inventory:** 48 + 26 + 353 = 427 public theorem declarations (new general layer, preserved order-six split, inherited foundation) in 28 pure-Init library modules. With 44 private theorems, 182 public and 17 private named definitions: 670 named declarations, excluding 12 anonymous instances.
- 20 single-fault + 12 algebraic/combinatorial = 32/32 Python controls. C31 changes the expected complex cactus rank for `(1,2,3)` from 6 to 8 in memory and requires the mathematical checker to reject it.
- **Lean probes:** 12/12 paired accepted proofs and 20/20 rejected altered proof attempts and source mutants (12 + 8). Each paired probe compares an accepted proof with a rejected altered proof attempt. Rejection is not a proof that the goal is false. M03 asks for a true bound: permuting the letters of `(3,1,2)` gives rank at least 12, but the supplied argument only gives 6. M08 also has a true goal: the empty product has rank one, but the proof tries to use a positive-order result at order zero. For M02, `(0,2,3)` has only 10 distinct words, fewer than 12.

The warning-free public Lean tree (source-list SHA-256 `59a43f75…`) passed `verify.py --with-lean` from `/` on read-only `0555/0444` copies. Both runs passed `lake --wfail build All Audit` with zero warnings and `leanchecker --fresh All`. The result digests are bit-identical (`x86_64 == aarch64`, `7ca88cc8…`), including matching 427/427 axiom audits (`175a2be6…`). Times were 704.3 s and 227.4 s respectively. Separately on `x86_64`, `leanexport` produced 43,829,422 bytes (`0abacfea…`); Rust `nanoda 0.4.31` checked 4,166 declarations with zero type errors. The earlier pre-polish Dual-ISA digest was `b6d20fbc…`. These are recorded Lean results, not timings of the current Python checks.

Copyright 2026 Keven Crick · [Apache-2.0](LICENSE) · [ORCID](https://orcid.org/0009-0005-1705-5205)
