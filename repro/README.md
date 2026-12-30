# Exact Tensor Rank and Comon's Equality for General Mixed-Multiplicity Monomials: Arbitrary-Field Lower Bounds and Complex Equality in Pure-Init Lean 4

Keven Crick · Independent Researcher · Version 1.0.0 · 2026-12-30 · Apache-2.0  
Version DOI: [10.5281/zenodo.25774612](https://doi.org/10.5281/zenodo.25774612) · Concept DOI: [10.5281/zenodo.25774611](https://doi.org/10.5281/zenodo.25774611)

## What is proved

For a nonnegative tuple with positive head `A = (a,b₁,…,bₙ)`, let `D_A` be the tensor that is one exactly on words of content A. Over every field, its ordinary rank is at least the product of the `bᵢ + 1`. The bound holds for any positive head. After dropping absent letters, choosing a least positive coordinate gives the strongest bound: for `(1,2,3)` the three bounds are 12, 8 and 6.

If `0 < a ≤ bᵢ` for each tail coordinate and the field has `bᵢ + 1` distinct roots of unity of order dividing `bᵢ + 1` for each i, the upper bound matches, even for weighted symmetric rank. The proof is factorial-free, but uses inverses of node differences. Over ℂ the roots exist and scalar weights can be absorbed. The complex specialization is written mathematics, not a Lean construction of ℂ.

**Contributions:** Original Discovery (the mixed lower bound), Formalization and Independent Verification. The smaller order-six lower bounds follow from the general one; the rational and GF(5) upper witnesses remain useful without the full roots hypothesis. This is not classified as Rediscovery + Extension, nor is it a claim that every declaration is a new discovery. See [prior art](ATTRIBUTION.md) for the bounded literature check through 2026-12-30 UTC, including Han–Ju–Kim–Kim–Sim, Remark 4.4, and Liu's uniform truncation theorem. This check was not exhaustive.

**Compounding Leverage:** the two-span basis selection in `Basis.lean` and the cut in `Drop.lean` work without genericity assumptions. With total order d and `L = Aₓ + 1` for positive `Aₓ`, `Mix.truncation` gives `r_k ≥ h_k + r_(k−L)` (subtract L from k) for `L ≤ k ≤ d`. `Mix.cascade` bounds covers for `0 ≤ k ≤ d`; exact covers under the roots and minimum-head hypotheses at intermediate degrees are proved on paper and illustrated by 14 grids. Lean proves full-order equality in `Mix.all_lists`. The positive-order hypothesis belongs to `Mix.rank_spec`, not the definition of rank.

## Complex ordinary/Waring rank vs. complex Segre cactus rank

Over ℂ, for sorted positive A and box volume P (product of the exponents incremented by one), ordinary and Waring rank B are obtained by dividing P by one plus the smallest exponent. Segre cactus rank C is obtained by dividing P by one plus the largest. B is also a field-independent lower bound on ordinary tensor rank.

| Tuple `A` | Order `d` | Box `P` | Cactus Rank `C` | Exact Rank `B` | Ratio `B / C` | Multinomial `M(A)` |
|---|---:|---:|---:|---:|---:|---:|
| `(1, 2, 3)` | `6` | `24` | `6` | `12` | `2.00x` | `60` |
| `(2, 2, 3)` | `7` | `36` | `9` | `12` | `1.33x` | `210` |
| `(2, 3, 5)` | `10` | `72` | `12` | `24` | `2.00x` | `2,520` |
| `(1, 1, 2, 2)` | `6` | `36` | `12` | `18` | `1.50x` | `180` |
| `(1, 1, 1, 1, 2)` | `6` | `48` | `16` | `24` | `1.50x` | `360` |
| `(1, 2, 2, 3)` | `8` | `72` | `18` | `36` | `2.00x` | `1,680` |
| `(2, 2, 2, 3)` | `9` | `108` | `27` | `36` | `1.33x` | `7,560` |

## Characteristic and scope

- `d! ≠ 0` in the field suffices for the weighted tensor–polynomial identification, including in positive characteristic. Over GF(5), `XY = 4[(X+Y)²−(X−Y)²]` has rank two, as does the corresponding matrix. Nonvanishing of the multinomial alone does not suffice: over GF(3), the multinomial for `(3,3)` is 20, nonzero modulo 3, but `(X+Y)⁶ − (X+2Y)⁶ = X³Y³` has weighted polynomial rank two while the flattening gives tensor rank at least four.
- **GF(2) and GF(5) finite-field examples** (checked in `verify_all.py`): over GF(2), the ordinary and weighted symmetric ranks for `(1,1)`, `(1,2)`, `(1,3)`, `(2,2)` and `(1,1,1)` are respectively `(2,3)`, `(3,∞)`, `(4,∞)`, `(5,∞)` and `(5,7)`. Infinity means no symmetric decomposition. In characteristic two the third-order permanent equals the determinant as a tensor. Its ordinary rank five is due to Krishna & Makam (2018, `arXiv:1801.00496v1`, Thm. 1.3); the comparison with seven is over GF(2).
- GF(5) has no nontrivial cube roots of unity. Zero-sum nodes still give ranks 18 and 24 for `(1,1,2,2)` and `(1,1,1,1,2)`. Fourth roots give rank four for `(3,3)` although the diagonal vanishes. `Mix.rational_head_one` in `All.lean` uses the inherited rational upper bound.

## Reproduction files

- `lean/`: pure Init, Lean 4.37.0, no external packages. Across 28 library modules, 48 public theorem declarations in the new general layer + 26 order-six split + 353 inherited = 427 audited in `Audit.lean`. Including 44 private theorems and 182 public and 17 private named definitions gives 670 named declarations, excluding 12 anonymous instances.
- `source_edits.json`: 10 comment lines and four tactic lines changed, zero theorem types changed. `lean_verification_receipt.json` contains both replays and the axiom table.
- `verify_all.py`: checks `SHA256SUMS`, sources, receipts and exact arithmetic against `expected_output.json`. 20 single-fault + 12 algebraic/combinatorial = 32/32 Python controls. C31 changes the expected complex cactus rank for `(1,2,3)` from 6 to 8 in memory and requires the mathematical checker to reject it.
- `verify.py --with-lean`: builds and audits Lean, runs planted-false and corrupted-object controls, and runs `lean_mutants.json`: 12/12 paired accepted proofs and 20/20 rejected altered proof attempts and source mutants (12 paired attempts plus 8 source mutations).

Each paired probe compares an accepted proof with a rejected altered proof attempt. Rejection is not a proof that the goal is false. M03 asks for a true bound: permuting the letters of `(3,1,2)` gives rank at least 12, but the supplied argument only gives 6. M08 also has a true goal: the empty product has rank one, but the proof tries to use a positive-order result at order zero. For M02, `(0,2,3)` has only 10 distinct words, fewer than 12.

The warning-free public Lean tree (source-list SHA-256 `59a43f75…`) passed `verify.py --with-lean` from `/` on read-only `0555/0444` copies. Both runs passed `lake --wfail build All Audit` with zero warnings and `leanchecker --fresh All`. The result digests are bit-identical (`x86_64 == aarch64`, `7ca88cc8…`), including matching 427/427 axiom audits (`175a2be6…`). Times were 704.3 s and 227.4 s respectively. Separately on `x86_64`, `leanexport` produced 43,829,422 bytes (`0abacfea…`); Rust `nanoda 0.4.31` checked 4,166 declarations with zero type errors. The earlier pre-polish Dual-ISA digest was `b6d20fbc…`. These are recorded Lean results, not timings of the current Python checks.

## Verification Commands

From this directory, the commands require Python `3.11+` (standard library only), are strictly read-only safe (including absolute script paths from `/` on a `0555`/`0444` copy), and write no `__pycache__` or residual temporary files.

```bash
# 1. Fast pure-stdlib verification (< 10 s, no Lean toolchain required)
python3 -I -B verify_all.py

# 2. Full verification including Lean 4.37.0 build, --fresh leanchecker, and all 20 mutants
python3 -I -B verify.py --with-lean

# 3. Full verification with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 4. Write JSON summary including timings of full Lean verification
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /tmp/repro_summary.json
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unknown CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `ATTRIBUTION.md` for prior-art citations and companion release DOIs. No GitHub Actions workflows are included.
