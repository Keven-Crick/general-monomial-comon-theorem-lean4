import MonomialRank.Order5Exact
import MonomialRank.Order6Exact

/-!
# Slice Extensions, Concrete Finite-Field Witnesses (`GF2`, `GF5`), & Rational Comon Summary

Pure-`Init` Lean `4.37.0` witness & summary module for `MonomialRank`:
1. **Order-7 asymmetric ternary monomial (`monomial_223_rank_lb`):**
   Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
   `R_F(D_{2, 2, 3}) ≥ 12` (by Mode-0 slice to `D_{1, 2, 3}`).
2. **Characteristic-2 (`GF2`) non-vacuity witnesses:**
   - `gf2_perm4_rank_lb` (`R_{GF2}(D_{1,1,1,1}) ≥ 8`)
   - `gf2_D11b_rank_lb` (`∀ b, R_{GF2}(D_{1,1,b}) ≥ 2(b + 1)`)
   - `gf2_D122_rank_lb` (`R_{GF2}(D_{1,2,2}) ≥ 9`, since `char(GF2) = 2 ≠ 3`)
   - `gf2_D222_rank_lb` (`R_{GF2}(D_{2,2,2}) ≥ 9`)
3. **Characteristic-5 (`GF5`) EXACT Comon equality witnesses (`R_{GF5} = R^{sym}_{GF5}`):**
   - `gf5_perm4_exact_rank`: `R_{GF5}(D_{1,1,1,1}) = R^{sym}_{GF5}(D_{1,1,1,1}) = 8`
   - `gf5_D23_exact_rank`: `R_{GF5}(D_{2,3}) = R^{sym}_{GF5}(D_{2,3}) = 4` (4th roots of unity in `GF5`)
   - `gf5_D122_exact_rank`: `R_{GF5}(D_{1,2,2}) = R^{sym}_{GF5}(D_{1,2,2}) = 9`
   - `gf5_D1112_exact_rank`: `R_{GF5}(D_{1,1,1,2}) = R^{sym}_{GF5}(D_{1,1,1,2}) = 12`
   - `gf5_D123_exact_rank`: `R_{GF5}(D_{1,2,3}) = R^{sym}_{GF5}(D_{1,2,3}) = 12`
   - `gf5_D223_rank_lb`: `R_{GF5}(D_{2,2,3}) ≥ 12`
4. **Master Rational (`QRat`) Comon Summary (`comon_monomials_qrat_summary`):**
   Exact `R_{QRat} = R^{sym}_{QRat}` for both infinite families (`D_{1,b}`, `D_{1,1,b}`),
   `D_{1,1,1,1}` (`8`), all previously open order-5 asymmetric monomials (`D_{1,2,2}` = `9`,
   `D_{1,1,1,2}` = `12`, answering Han–Ju–Kim–Kim–Sim `arXiv:2612.34894v1` Remark 4.4),
   and the first asymmetric order-6 monomial `D_{1,2,3}` (`12` = `2×` cactus rank `6`),
   plus exact `QRat` unmixed/Waring rank for all `D_{1, b₀, …, b_{k-1}}`.
-/

namespace MonomialRank

section SliceExtensions

variable {F : Type} [Field F]

/-- **Order-7 Asymmetric Ternary Monomial Lower Bound (`monomial_223_rank_lb`):**
Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
`HasTensorRank (monomialTensor (d := 7) (exp3 2 2 3)) R → 12 ≤ R`. -/
theorem monomial_223_rank_lb (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {R : Nat} (hR : HasTensorRank (monomialTensor (F := F) (d := 7) (exp3 2 2 3)) R) :
    12 ≤ R := by
  have hsl := slice0_rank_le (d := 5) (j := ⟨0, by omega⟩) hR
  have hdec : decExp (exp3 2 2 3) ⟨0, by omega⟩ = exp3 1 2 3 := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 => simp
  have hfeq : slice0 (⟨0, by omega⟩ : Fin 3) (monomialTensor (F := F) (d := 7) (exp3 2 2 3)) =
              monomialTensor (F := F) (d := 6) (exp3 1 2 3) := by
    funext idx
    have h := slice0_monomialTensor_pos (F := F) (d := 6) (a := exp3 2 2 3) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
    rw [hdec] at h; exact h
  rw [hfeq] at hsl
  exact monomial_123_rank_lb h2 h3 hsl

end SliceExtensions

section GF2Witnesses

/-- Non-vacuity witness in `char = 2` (`GF2`): `R_{GF2}(D_{1,1,1,1}) ≥ 8`. -/
theorem gf2_perm4_rank_lb {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := GF2) (d := 4) (fun _ : Fin 4 => 1)) R) :
    8 ≤ R :=
  perm4_rank_lb hR

/-- Non-vacuity witness in `char = 2` (`GF2`): `∀ b, R_{GF2}(D_{1,1,b}) ≥ 2(b + 1)`. -/
theorem gf2_D11b_rank_lb (b : Nat) {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := GF2) (d := b + 2) (exp3 1 1 b)) R) :
    2 * (b + 1) ≤ R :=
  ternary_11b_rank_lb hR

/-- Non-vacuity witness in `char = 2 ≠ 3` (`GF2`): `R_{GF2}(D_{1,2,2}) ≥ 9`! -/
theorem gf2_D122_rank_lb {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := GF2) (d := 5) (exp3 1 2 2)) R) :
    9 ≤ R :=
  monomial_122_rank_lb (fun h => Bool.noConfusion h : Field.ofNat (F := GF2) 3 ≠ 0) hR

/-- Non-vacuity witness in `char = 2` (`GF2`): `R_{GF2}(D_{2,2,2}) ≥ 9`. -/
theorem gf2_D222_rank_lb {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := GF2) (d := 6) (exp3 2 2 2)) R) :
    9 ≤ R := by
  have he : exp3 2 2 2 = (fun _ : Fin 3 => 2) := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 => simp [exp3]
  rw [he] at hR
  exact monomial_222_rank_lb hR

end GF2Witnesses

section GF5Witnesses

private theorem gf5_char2 : Field.ofNat (F := GF5) 2 ≠ 0 :=
  GF5.charGt_four 2 (by omega) (by omega)

private theorem gf5_char3 : Field.ofNat (F := GF5) 3 ≠ 0 :=
  GF5.charGt_four 3 (by omega) (by omega)

/-- Zero-sum distinct tuple in `GF5` of length `2` (`{1, 4}`, `1 + 4 = 0 mod 5`). -/
private def gf5Z2 : Fin 2 → GF5
  | ⟨0, _⟩ => GF5.z1 | ⟨1, _⟩ => GF5.z4

/-- Zero-sum distinct tuple in `GF5` of length `3` (`{0, 1, 4}`, `0 + 1 + 4 = 0 mod 5`). -/
private def gf5Z3 : Fin 3 → GF5
  | ⟨0, _⟩ => GF5.z0 | ⟨1, _⟩ => GF5.z1 | ⟨2, _⟩ => GF5.z4

/-- Zero-sum distinct tuple in `GF5` of length `4` (`{1, 2, 3, 4}`, `1 + 2 + 3 + 4 = 0 mod 5`). -/
private def gf5Z4 : Fin 4 → GF5
  | ⟨0, _⟩ => GF5.z1 | ⟨1, _⟩ => GF5.z2 | ⟨2, _⟩ => GF5.z3 | ⟨3, _⟩ => GF5.z4

private theorem gf5Z2_inj : ∀ i j : Fin 2, i ≠ j → gf5Z2 i ≠ gf5Z2 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 | 1, 0 => exact fun h => GF5.noConfusion h

private theorem gf5Z2_sum : finSum 2 gf5Z2 = 0 := rfl

private theorem gf5Z3_inj : ∀ i j : Fin 3, i ≠ j → gf5Z3 i ≠ gf5Z3 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact fun h => GF5.noConfusion h

private theorem gf5Z3_sum : finSum 3 gf5Z3 = 0 := rfl

private theorem gf5Z4_inj : ∀ i j : Fin 4, i ≠ j → gf5Z4 i ≠ gf5Z4 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => exact fun h => GF5.noConfusion h

private theorem gf5Z4_sum : finSum 4 gf5Z4 = 0 := rfl

/-- Exact `GF5` Comon witness for `D_{1, 1, 1, 1}` (`perm_4`): `R_{GF5} = R^{sym}_{GF5} = 8`. -/
theorem gf5_perm4_exact_rank :
    HasSymRank (monomialTensor (F := GF5) (d := 4) (fun _ : Fin 4 => 1)) 8 ∧
    ∀ R, HasTensorRank (monomialTensor (F := GF5) (d := 4) (fun _ : Fin 4 => 1)) R → 8 ≤ R := by
  have hub := monomial_waring_ub_zero_sum (F := GF5) (k := 3) (fun _ : Fin 3 => 1)
    (fun _ => gf5Z2) (fun _ => gf5Z2_inj) (fun _ => gf5Z2_sum)
  have hprod : finProdNat 3 (fun _ : Fin 3 => 1 + 1) = 8 := by simp [finProdNat]
  have hd : 1 + finSumNat 3 (fun _ : Fin 3 => 1) = 4 := by simp [finSumNat]
  have he : consExp 1 (fun _ : Fin 3 => 1) = (fun _ : Fin 4 => 1) := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 | 3 => simp [consExp]
  rw [hprod, he] at hub
  have hub4 : HasSymRank (monomialTensor (F := GF5) (d := 4) (fun _ : Fin 4 => 1)) 8 := by
    rw [hd] at hub; exact hub
  exact ⟨hub4, fun _ hR => perm4_rank_lb hR⟩

/-- Exact `GF5` Comon witness for `D_{2, 3}` via 4th roots of unity `{1, 2, 3, 4}` in `GF5`:
`R_{GF5}(D_{2, 3}) = R^{sym}_{GF5}(D_{2, 3}) = 4`! -/
theorem gf5_D23_exact_rank :
    HasSymRank (monomialTensor (F := GF5) (d := 5) (exp2 2 3)) 4 ∧
    ∀ R, HasTensorRank (monomialTensor (F := GF5) (d := 5) (exp2 2 3)) R → 4 ≤ R := by
  refine ⟨?_, fun _ hR => binary_monomial_rank_lb (a := 2) (b := 3) (by omega) (by omega) hR⟩
  -- Explicit 4-term symmetric decomposition: `4⁻¹ * ∑_{a ∈ {1,2,3,4}} a * (x + a*y)^{⊗ 5}`
  refine ⟨fun r => GF5.z4 * gf5Z4 r,
          fun r j => if j.val = 0 then GF5.z1 else gf5Z4 r,
          fun idx => ?_⟩
  have hpow : ∀ r : Fin 4,
      symPower (d := 5) (fun j => if j.val = 0 then GF5.z1 else gf5Z4 r) idx =
      Field.pow (gf5Z4 r) (countVal idx ⟨1, by omega⟩) := by
    intro r
    unfold symPower
    have hgen : ∀ (m : Nat) (f : Fin m → Fin 2),
        finProd m (fun s => if (f s).val = 0 then GF5.z1 else gf5Z4 r) =
        Field.pow (gf5Z4 r) (countVal f ⟨1, by omega⟩) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro f
        rw [finProd_succ, countVal, ihm (fun s => f s.castSucc)]
        rcases hlast : f ⟨m, Nat.lt_succ_self m⟩ with ⟨v, hv⟩
        match v with
        | 0 =>
          have hne : (⟨0, hv⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte, Nat.add_zero]
          exact Field.mul_one _
        | 1 =>
          simp only [Nat.reduceEqDiff, ↓reduceIte]
          change Field.pow (gf5Z4 r) (countVal (fun s => f s.castSucc) ⟨1, by omega⟩) * gf5Z4 r =
                 Field.pow (gf5Z4 r) (countVal (fun s => f s.castSucc) ⟨1, by omega⟩ + 1)
          rw [Field.pow]
    exact hgen 5 idx
  rw [finSum_congr (fun r => by rw [hpow r])]
  have hsum : countVal idx ⟨0, by omega⟩ + countVal idx ⟨1, by omega⟩ = 5 := by
    have h := countVal_sum (d := 5) (n := 2) idx
    simp only [finSumNat, Nat.zero_add] at h
    exact h
  have hle5 : countVal idx ⟨1, by omega⟩ ≤ 5 := by omega
  have hval : monomialTensor (F := GF5) (d := 5) (exp2 2 3) idx =
              if countVal idx ⟨1, by omega⟩ = 3 then (1 : GF5) else 0 := by
    unfold monomialTensor
    by_cases h3 : countVal idx ⟨1, by omega⟩ = 3
    · have h0 : countVal idx ⟨0, by omega⟩ = 2 := by omega
      have hall : ∀ j : Fin 2, countVal idx j = exp2 2 3 j := by
        intro j; rcases j with ⟨jv, _⟩; match jv with | 0 => exact h0 | 1 => exact h3
      simp only [eq_true hall, eq_true h3, ↓reduceIte]
    · have hnot : ¬ (∀ j : Fin 2, countVal idx j = exp2 2 3 j) := fun hall => h3 (hall ⟨1, by omega⟩)
      simp only [eq_false hnot, eq_false h3, ↓reduceIte]
  rw [hval]
  generalize countVal idx ⟨1, by omega⟩ = c at hle5 ⊢
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl

/-- Exact `GF5` Comon witness for `D_{1, 2, 2}`: `R_{GF5}(D_{1, 2, 2}) = R^{sym}_{GF5}(D_{1, 2, 2}) = 9`. -/
theorem gf5_D122_exact_rank :
    HasSymRank (monomialTensor (F := GF5) (d := 5) (exp3 1 2 2)) 9 ∧
    ∀ R, HasTensorRank (monomialTensor (F := GF5) (d := 5) (exp3 1 2 2)) R → 9 ≤ R := by
  have hub := monomial_waring_ub_zero_sum (F := GF5) (k := 2) (exp2 2 2)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z3)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z3_inj)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z3_sum)
  have hprod : finProdNat 2 (fun i : Fin 2 => exp2 2 2 i + 1) = 9 := by simp [finProdNat, exp2]
  have hd : 1 + finSumNat 2 (exp2 2 2) = 5 := by simp [finSumNat, exp2]
  have he : consExp 1 (exp2 2 2) = exp3 1 2 2 := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 => simp [consExp, exp2, exp3]
  rw [hprod, he] at hub
  have hub5 : HasSymRank (monomialTensor (F := GF5) (d := 5) (exp3 1 2 2)) 9 := by
    rw [hd] at hub; exact hub
  exact ⟨hub5, fun _ hR => monomial_122_rank_lb gf5_char3 hR⟩

/-- Exact `GF5` Comon witness for `D_{1, 1, 1, 2}`: `R_{GF5}(D_{1, 1, 1, 2}) = R^{sym}_{GF5}(D_{1, 1, 1, 2}) = 12`. -/
theorem gf5_D1112_exact_rank :
    HasSymRank (monomialTensor (F := GF5) (d := 5) (exp4 1 1 1 2)) 12 ∧
    ∀ R, HasTensorRank (monomialTensor (F := GF5) (d := 5) (exp4 1 1 1 2)) R → 12 ≤ R := by
  have hub := monomial_waring_ub_zero_sum (F := GF5) (k := 3) (exp3 1 1 2)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z2 | 2 => exact gf5Z3)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z2_inj | 2 => exact gf5Z3_inj)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 | 1 => exact gf5Z2_sum | 2 => exact gf5Z3_sum)
  have hprod : finProdNat 3 (fun i : Fin 3 => exp3 1 1 2 i + 1) = 12 := by simp [finProdNat, exp3]
  have hd : 1 + finSumNat 3 (exp3 1 1 2) = 5 := by simp [finSumNat, exp3]
  have he : consExp 1 (exp3 1 1 2) = exp4 1 1 1 2 := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 | 3 => simp [consExp, exp3, exp4]
  rw [hprod, he] at hub
  have hub5 : HasSymRank (monomialTensor (F := GF5) (d := 5) (exp4 1 1 1 2)) 12 := by
    rw [hd] at hub; exact hub
  exact ⟨hub5, fun _ hR => monomial_1112_rank_lb gf5_char2 gf5_char3 hR⟩

/-- Exact `GF5` Comon witness for `D_{1, 2, 3}`: `R_{GF5}(D_{1, 2, 3}) = R^{sym}_{GF5}(D_{1, 2, 3}) = 12`. -/
theorem gf5_D123_exact_rank :
    HasSymRank (monomialTensor (F := GF5) (d := 6) (exp3 1 2 3)) 12 ∧
    ∀ R, HasTensorRank (monomialTensor (F := GF5) (d := 6) (exp3 1 2 3)) R → 12 ≤ R := by
  have hub := monomial_waring_ub_zero_sum (F := GF5) (k := 2) (exp2 2 3)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 => exact gf5Z3 | 1 => exact gf5Z4)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 => exact gf5Z3_inj | 1 => exact gf5Z4_inj)
    (fun i => by rcases i with ⟨iv, _⟩; match iv with | 0 => exact gf5Z3_sum | 1 => exact gf5Z4_sum)
  have hprod : finProdNat 2 (fun i : Fin 2 => exp2 2 3 i + 1) = 12 := by simp [finProdNat, exp2]
  have hd : 1 + finSumNat 2 (exp2 2 3) = 6 := by simp [finSumNat, exp2]
  have he : consExp 1 (exp2 2 3) = exp3 1 2 3 := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 => simp [consExp, exp2, exp3]
  rw [hprod, he] at hub
  have hub6 : HasSymRank (monomialTensor (F := GF5) (d := 6) (exp3 1 2 3)) 12 := by
    rw [hd] at hub; exact hub
  exact ⟨hub6, fun _ hR => monomial_123_rank_lb gf5_char2 gf5_char3 hR⟩

/-- Non-vacuity witness in `char = 5` (`GF5`): `R_{GF5}(D_{2, 2, 3}) ≥ 12`. -/
theorem gf5_D223_rank_lb {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := GF5) (d := 7) (exp3 2 2 3)) R) :
    12 ≤ R :=
  monomial_223_rank_lb gf5_char2 gf5_char3 hR

end GF5Witnesses

section RationalSummary

/-- **Master Rational (`QRat`) Comon's Conjecture Summary (`comon_monomials_qrat_summary`):**
Bundles all exact rational tensor-rank = Waring-rank equalities proved in `MonomialRank`:
1. Every binary monomial `D_{1, b}` (`b ≥ 1`): `R = R^{sym} = b + 1`.
2. Every ternary monomial `D_{1, 1, b}` (`b ≥ 1`): `R = R^{sym} = 2(b + 1)`.
3. `D_{1, 1, 1, 1}` (`perm_4`): `R = R^{sym} = 8`.
4. `D_{1, 2, 2}`: `R = R^{sym} = 9` (resolving `arXiv:2612.34894v1` Remark 4.4 #1).
5. `D_{1, 1, 1, 2}`: `R = R^{sym} = 12` (resolving `arXiv:2612.34894v1` Remark 4.4 #2).
6. `D_{1, 2, 3}`: `R = R^{sym} = 12` (`2×` cactus rank `6`, first asymmetric order-6 monomial).
7. Every `D_{1, b₀, …, b_{k-1}}` (`∀ i, 1 ≤ b i`): exact rational Waring & unmixed rank `∏ (b_i + 1)`. -/
theorem comon_monomials_qrat_summary :
    (∀ b : Nat, 1 ≤ b →
      HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat 1 (fun _ : Fin 1 => b))
        (consExp 1 (fun _ : Fin 1 => b))) (b + 1) ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 1 + finSumNat 1 (fun _ : Fin 1 => b))
        (consExp 1 (fun _ : Fin 1 => b))) R → b + 1 ≤ R) ∧
    (∀ b : Nat, 1 ≤ b →
      HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat 2 (exp2 1 b))
        (consExp 1 (exp2 1 b))) (2 * (b + 1)) ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 1 + finSumNat 2 (exp2 1 b))
        (consExp 1 (exp2 1 b))) R → 2 * (b + 1) ≤ R) ∧
    (HasSymRank (monomialTensor (F := QRat) (d := 4) (fun _ : Fin 4 => 1)) 8 ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 4) (fun _ : Fin 4 => 1)) R → 8 ≤ R) ∧
    (HasSymRank (monomialTensor (F := QRat) (d := 5) (exp3 1 2 2)) 9 ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 5) (exp3 1 2 2)) R → 9 ≤ R) ∧
    (HasSymRank (monomialTensor (F := QRat) (d := 5) (exp4 1 1 1 2)) 12 ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 5) (exp4 1 1 1 2)) R → 12 ≤ R) ∧
    (HasSymRank (monomialTensor (F := QRat) (d := 6) (exp3 1 2 3)) 12 ∧
      ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 6) (exp3 1 2 3)) R → 12 ≤ R) ∧
    (∀ (k : Nat) (b : Fin k → Nat), (∀ i, 1 ≤ b i) →
      HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat k b) (consExp 1 b))
        (finProdNat k (fun i => b i + 1)) ∧
      ∀ R, HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat k b) (consExp 1 b)) R →
        finProdNat k (fun i => b i + 1) ≤ R) := by
  refine ⟨fun _ hb => binary_monomial_exact_rank_qrat hb,
          fun _ hb => ternary_11b_exact_rank_qrat hb,
          ?_, monomial_122_exact_rank_qrat, monomial_1112_exact_rank_qrat,
          monomial_123_exact_rank_qrat,
          fun _ b hb => monomial_sym_rank_exact_qrat b hb⟩
  have hub := monomial_waring_ub_qrat (k := 3) (fun _ : Fin 3 => 1) (fun _ => Nat.le_refl 1)
  have hprod : finProdNat 3 (fun _ : Fin 3 => 1 + 1) = 8 := by simp [finProdNat]
  have hd : 1 + finSumNat 3 (fun _ : Fin 3 => 1) = 4 := by simp [finSumNat]
  have he : consExp 1 (fun _ : Fin 3 => 1) = (fun _ : Fin 4 => 1) := by
    funext i; rcases i with ⟨iv, _⟩; match iv with | 0 | 1 | 2 | 3 => simp [consExp]
  rw [hprod, he] at hub
  have hub4 : HasSymRank (monomialTensor (F := QRat) (d := 4) (fun _ : Fin 4 => 1)) 8 := by
    rw [hd] at hub; exact hub
  exact ⟨hub4, fun _ hR => perm4_rank_lb hR⟩

end RationalSummary

end MonomialRank
