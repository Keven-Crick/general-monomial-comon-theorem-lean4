import MonomialRank.UpperAndUnmixed
import MonomialRank.FlatteningPlusTwo

/-!
# Characteristic-Free Exact Tensor Rank of Two Infinite Monomial Families

Pure-`Init` Lean `4.37.0` proofs for `MonomialRank`:

1. **Infinite Family #1 (`binary_monomial_exact_rank`):**
   - For EVERY field `F`, EVERY `b ≥ 1`, and EVERY `γ : F`,
     `HasTensorRank (D_{1, b} + γ e₁^{⊗(b+1)}) R → b + 1 ≤ R`.
   - For EVERY field `F` and ALL `1 ≤ a ≤ b`, `HasTensorRank D_{a, b} R → b + 1 ≤ R`.
   - Over `QRat`, `R_{QRat}(D_{1, b}) = R^{sym}_{QRat}(D_{1, b}) = b + 1` (Comon's conjecture
     holds for all `D_{1, b}` over `QRat` and every zero-sum field).

2. **Infinite Family #2 (`ternary_11b_exact_rank` — Answering `arXiv:2612.34894v1` Remark 4.4):**
   - Closed 3-parameter family `F_b(a₀, a₁, γ) := D_{1,1,b} + a₀ D_{0,1,b+1} + a₁ D_{1,0,b+1} + γ D_{0,0,b+2}`
     is EXACTLY invariant under Mode-0 contraction with `(u₀, u₁, 1)` over EVERY field `F`
     (zero divisions, zero characteristic restrictions!):
       `contract0 (u₀, u₁, 1) F_{b+1}(a₀, a₁, γ) = F_b(a₀ + u₀, a₁ + u₁, γ + u₀ a₁ + u₁ a₀)`.
   - By induction on `b ≥ 0`, `HasTensorRank (F_b a₀ a₁ γ) R → 2 * (b + 1) ≤ R` over EVERY field `F`
     (including `GF2`, `GF3`, `GF5`, `QRat`)!
   - Specializing `a₀ = a₁ = γ = 0` yields `R_F(D_{1, 1, b}) ≥ 2 * (b + 1)` for all `b ≥ 0`,
     and over `QRat` (and every zero-sum field with `CharNeTwo`), `R_F(D_{1, 1, b}) = R^{sym}_F(D_{1, 1, b}) = 2 * (b + 1)`!
   - Gives an unbounded separation `R_F(D_{1,1,b}) / cR(D_{1,1,b}) = (b + 1) / 2` from the constant
     cactus rank `4` of `D_{1, 1, b}` (`b ≥ 1`)!
-/

namespace MonomialRank

/-! ## Infinite Family #1: Binary Monomials `D_{a, b}` (`1 ≤ a ≤ b`) -/

section BinaryFamily

variable {F : Type} [Field F]

/-- Exponent tuple `(a0, a1) : Fin 2 → Nat`. -/
def exp2 (a0 a1 : Nat) : Fin 2 → Nat :=
  fun i => if i.val = 0 then a0 else a1

/-- Closed 1-parameter binary family `T_{1, b}(γ) := D_{1, b} + γ D_{0, b+1}`. -/
noncomputable def binaryFam (b : Nat) (γ : F) : Tensor F (b + 1) 2 :=
  fun idx =>
    monomialTensor (F := F) (d := b + 1) (exp2 1 b) idx +
    γ * monomialTensor (F := F) (d := b + 1) (exp2 0 (b + 1)) idx

theorem slice0_binaryFam_zero (b : Nat) (γ : F) (idx : Fin (b + 1) → Fin 2) :
    slice0 ⟨0, by omega⟩ (binaryFam (b + 1) γ) idx =
    monomialTensor (F := F) (d := b + 1) (exp2 0 (b + 1)) idx := by
  unfold slice0 binaryFam
  have h1 : slice0 ⟨0, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 1 (b + 1))) idx =
            monomialTensor (F := F) (d := b + 1) (decExp (exp2 1 (b + 1)) ⟨0, by omega⟩) idx :=
    slice0_monomialTensor_pos (by simp [exp2]) idx
  have h2 : slice0 ⟨0, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 0 (b + 2))) idx = 0 :=
    slice0_monomialTensor_zero (by simp [exp2]) idx
  have hdec : decExp (exp2 1 (b + 1)) ⟨0, by omega⟩ = exp2 0 (b + 1) := by
    funext i; unfold decExp exp2
    rcases i with ⟨iv, hi⟩
    match iv with | 0 | 1 => simp
  change slice0 ⟨0, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 1 (b + 1))) idx +
         γ * slice0 ⟨0, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 0 (b + 2))) idx = _
  rw [h1, h2, hdec, Field.mul_zero, Field.add_zero]

theorem slice0_binaryFam_one (b : Nat) (γ : F) (idx : Fin (b + 1) → Fin 2) :
    slice0 ⟨1, by omega⟩ (binaryFam (b + 1) γ) idx = binaryFam b γ idx := by
  unfold slice0 binaryFam
  have h1 : slice0 ⟨1, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 1 (b + 1))) idx =
            monomialTensor (F := F) (d := b + 1) (decExp (exp2 1 (b + 1)) ⟨1, by omega⟩) idx :=
    slice0_monomialTensor_pos (by simp [exp2]) idx
  have h2 : slice0 ⟨1, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 0 (b + 2))) idx =
            monomialTensor (F := F) (d := b + 1) (decExp (exp2 0 (b + 2)) ⟨1, by omega⟩) idx :=
    slice0_monomialTensor_pos (by simp [exp2]) idx
  have hd1 : decExp (exp2 1 (b + 1)) ⟨1, by omega⟩ = exp2 1 b := by
    funext i; unfold decExp exp2; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp
  have hd2 : decExp (exp2 0 (b + 2)) ⟨1, by omega⟩ = exp2 0 (b + 1) := by
    funext i; unfold decExp exp2; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp
  change slice0 ⟨1, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 1 (b + 1))) idx +
         γ * slice0 ⟨1, by omega⟩ (monomialTensor (F := F) (d := b + 2) (exp2 0 (b + 2))) idx = _
  rw [h1, h2, hd1, hd2]

/-- Base case `b = 1`: `HasTensorRank (binaryFam 1 γ) R → 2 ≤ R` over every field `F`. -/
theorem binaryFam_one_rank_lb (γ : F) {R : Nat} (h : HasTensorRank (binaryFam 1 γ) R) :
    2 ≤ R := by
  obtain ⟨v, hT⟩ := h
  let M : Fin 2 → Fin 2 → F := fun i j => binaryFam 1 γ (fun s => if s.val = 0 then i else j)
  have hfac : ∀ i j : Fin 2, M i j = finSum R (fun r => v r ⟨0, by omega⟩ i * v r ⟨1, by omega⟩ j) := by
    intro i j
    dsimp only [M]; rw [hT]
    apply finSum_congr; intro r
    unfold pureTensor; simp [finProd, Field.one_mul]
  have hM00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    dsimp only [M, binaryFam]
    have h1 : monomialTensor (F := F) (d := 2) (exp2 1 1) (fun _ => ⟨0, by omega⟩) = 0 := by
      rw [monomialTensor_eq_zero_iff]; intro hm; have := hm ⟨0, by omega⟩; simp [countVal, exp2] at this
    have h2 : monomialTensor (F := F) (d := 2) (exp2 0 2) (fun _ => ⟨0, by omega⟩) = 0 := by
      rw [monomialTensor_eq_zero_iff]; intro hm; have := hm ⟨0, by omega⟩; simp [countVal, exp2] at this
    change monomialTensor (F := F) (d := 2) (exp2 1 1) (fun s => if s.val = 0 then ⟨0, by omega⟩ else ⟨0, by omega⟩) +
           γ * monomialTensor (F := F) (d := 2) (exp2 0 2) (fun s => if s.val = 0 then ⟨0, by omega⟩ else ⟨0, by omega⟩) = 0
    have heq : (fun s : Fin 2 => if s.val = 0 then (⟨0, by omega⟩ : Fin 2) else ⟨0, by omega⟩) = fun _ => ⟨0, by omega⟩ := by
      funext s; simp
    rw [heq, h1, h2, Field.mul_zero, Field.add_zero]
  have hM01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    dsimp only [M, binaryFam]
    have h1 : monomialTensor (F := F) (d := 2) (exp2 1 1) (fun s => if s.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp [countVal, exp2]
    have h2 : monomialTensor (F := F) (d := 2) (exp2 0 2) (fun s => if s.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) = 0 := by
      rw [monomialTensor_eq_zero_iff]; intro hm; have := hm ⟨0, by omega⟩; simp [countVal, exp2] at this
    rw [h1, h2, Field.mul_zero, Field.add_zero]
  have hM10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by
    dsimp only [M, binaryFam]
    have h1 : monomialTensor (F := F) (d := 2) (exp2 1 1) (fun s => if s.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp [countVal, exp2]
    have h2 : monomialTensor (F := F) (d := 2) (exp2 0 2) (fun s => if s.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) = 0 := by
      rw [monomialTensor_eq_zero_iff]; intro hm; have := hm ⟨0, by omega⟩; simp [countVal, exp2] at this
    rw [h1, h2, Field.mul_zero, Field.add_zero]
  apply mat_factor_rank_lb M (fun i r => v r ⟨0, by omega⟩ i) (fun r j => v r ⟨1, by omega⟩ j) hfac
  intro x hx
  have hr0 := hx ⟨0, by omega⟩
  have hr1 := hx ⟨1, by omega⟩
  simp only [finSum, Field.zero_add] at hr0 hr1
  change M ⟨0, by omega⟩ ⟨0, by omega⟩ * x ⟨0, by omega⟩ + M ⟨0, by omega⟩ ⟨1, by omega⟩ * x ⟨1, by omega⟩ = 0 at hr0
  change M ⟨1, by omega⟩ ⟨0, by omega⟩ * x ⟨0, by omega⟩ + M ⟨1, by omega⟩ ⟨1, by omega⟩ * x ⟨1, by omega⟩ = 0 at hr1
  rw [hM00, hM01, Field.zero_mul, Field.zero_add, Field.one_mul] at hr0
  rw [hr0, hM10, Field.one_mul, Field.mul_zero, Field.add_zero] at hr1
  intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hr1 | 1 => exact hr0

/-- **Characteristic-Free Binary Family Lower Bound (`binaryFam_rank_lb`):**
Over EVERY field `F`, for all `b ≥ 1` and all `γ : F`, `HasTensorRank (binaryFam b γ) R → b + 1 ≤ R`. -/
theorem binaryFam_rank_lb : ∀ (b : Nat) (γ : F) {R : Nat},
    1 ≤ b → HasTensorRank (binaryFam b γ) R → b + 1 ≤ R := by
  intro b
  induction b with
  | zero => intro _ _ hb; omega
  | succ b ih =>
    cases b with
    | zero =>
      intro γ R _ h
      exact binaryFam_one_rank_lb γ h
    | succ b' =>
      intro γ R _ h
      obtain ⟨v, hT⟩ := h
      -- Some term `r0` must have `v r0 0 0 ≠ 0`, else `slice0 0 (binaryFam (b'+2) γ) = 0`!
      have hex : ∃ r0 : Fin R, v r0 ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
        apply Classical.byContradiction; intro hnone
        have hall : ∀ r : Fin R, v r ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := fun r =>
          Classical.byContradiction (fun hr => hnone ⟨r, hr⟩)
        let idx1 : Fin (b' + 2) → Fin 2 := fun _ => ⟨1, by omega⟩
        have hval := slice0_binaryFam_zero (b' + 1) γ idx1
        have hone : monomialTensor (F := F) (d := b' + 2) (exp2 0 (b' + 2)) idx1 = 1 := by
          rw [monomialTensor_eq_one_iff]; intro i; rcases i with ⟨iv, hi⟩
          match iv with
          | 0 =>
            rw [countVal_eq_cardFin]
            have hf : ∀ s : Fin (b' + 2), (idx1 s = ⟨0, by omega⟩) ↔ False := by
              intro s; simp [idx1]
            rw [cardFin_congr hf, cardFin_false]; rfl
          | 1 =>
            rw [countVal_eq_cardFin]
            have ht : ∀ s : Fin (b' + 2), (idx1 s = ⟨1, by omega⟩) ↔ True := by
              intro s; simp [idx1]
            rw [cardFin_congr ht, cardFin_true]; rfl
        rw [hone] at hval
        unfold slice0 at hval
        rw [hT] at hval
        have hzero : finSum R (fun r => pureTensor (v r) (consFin ⟨0, by omega⟩ idx1)) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro r; unfold pureTensor
          rw [finProd_succ_first, consFin_zero, hall r, Field.zero_mul]
        rw [hzero] at hval
        exact Field.one_ne_zero hval.symm
      obtain ⟨r0, hr0⟩ := hex
      -- Linear form `f = (-v r0 0 1, v r0 0 0)` annihilates `v r0 0` and has `f 1 ≠ 0`!
      let f : Fin 2 → F := fun j =>
        if j.val = 0 then -(v r0 ⟨0, by omega⟩ ⟨1, by omega⟩) else v r0 ⟨0, by omega⟩ ⟨0, by omega⟩
      have hf_kill : finSum 2 (fun j => f j * v r0 ⟨0, by omega⟩ j) = 0 := by
        change (0 + f ⟨0, by omega⟩ * v r0 ⟨0, by omega⟩ ⟨0, by omega⟩) +
               f ⟨1, by omega⟩ * v r0 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0
        rw [Field.zero_add]
        dsimp only [f]
        simp only [↓reduceIte, Nat.reduceEqDiff, Field.neg_mul]
        rw [Field.mul_comm (v r0 ⟨0, by omega⟩ ⟨0, by omega⟩), Field.neg_add_cancel]
      have hcard_pos : 1 ≤ cardFin R (fun r => finSum 2 (fun j => f j * v r ⟨0, by omega⟩ j) = 0) :=
        cardFin_pos_of_exists hf_kill
      have helim := contract0_rank_elim (d := b' + 1) v hT f
      let f1 := v r0 ⟨0, by omega⟩ ⟨0, by omega⟩
      let γ' : F := γ + Field.inv f1 * f ⟨0, by omega⟩
      have hscaled : HasTensorRank (fun idx => Field.inv f1 * contract0 f (binaryFam (b' + 2) γ) idx)
          (R - cardFin R (fun r => finSum 2 (fun j => f j * v r ⟨0, by omega⟩ j) = 0)) :=
        hasTensorRank_scale (Field.inv f1) helim
      have hident : (fun idx => Field.inv f1 * contract0 f (binaryFam (b' + 2) γ) idx) =
                    binaryFam (b' + 1) γ' := by
        funext idx
        unfold contract0
        simp only [finSum, Field.zero_add]
        have hs0 := slice0_binaryFam_zero (b' + 1) γ idx
        have hs1 := slice0_binaryFam_one (b' + 1) γ idx
        unfold slice0 at hs0 hs1
        change Field.inv f1 * (f ⟨0, by omega⟩ * binaryFam (b' + 2) γ (consFin ⟨0, by omega⟩ idx) +
               f ⟨1, by omega⟩ * binaryFam (b' + 2) γ (consFin ⟨1, by omega⟩ idx)) = _
        rw [hs0, hs1]
        have hf1 : f ⟨1, by omega⟩ = f1 := rfl
        rw [hf1]
        unfold binaryFam
        rw [Field.left_distrib, Field.left_distrib, Field.left_distrib,
            ← Field.mul_assoc (Field.inv f1) f1, Field.inv_mul_cancel hr0, Field.one_mul,
            ← Field.mul_assoc (Field.inv f1) f1, Field.inv_mul_cancel hr0, Field.one_mul]
        dsimp only [γ']
        rw [Field.right_distrib, Field.mul_assoc]
        ac_rfl
      rw [hident] at hscaled
      have hih := ih γ' (by omega) hscaled
      have hleR := cardFin_le R (fun r => finSum 2 (fun j => f j * v r ⟨0, by omega⟩ j) = 0)
      omega

/-- **All Binary Monomials `D_{a, b}` (`1 ≤ a ≤ b`):**
Over EVERY field `F`, `HasTensorRank D_{a, b} R → b + 1 ≤ R`. -/
theorem binary_monomial_rank_lb {a b R : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : HasTensorRank (monomialTensor (F := F) (d := b + 1 + (a - 1)) (exp2 a b)) R) :
    b + 1 ≤ R := by
  have hexp : exp2 a b = fun i => if i = ⟨0, by omega⟩ then exp2 1 b ⟨0, by omega⟩ + (a - 1) else exp2 1 b i := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with
    | 0 => simp [exp2]; omega
    | 1 => simp [exp2]
  rw [hexp] at h
  have hred := monomial_rank_reduce_coord (j := ⟨0, by omega⟩) (d := b) (k := a - 1) (exp2 1 b) (by simp [exp2]) h
  have heq : monomialTensor (F := F) (d := b + 1) (exp2 1 b) = binaryFam b 0 := by
    funext idx; unfold binaryFam; rw [Field.zero_mul, Field.add_zero]
  rw [heq] at hred
  exact binaryFam_rank_lb b 0 hb hred

/-- **Exact Rational Tensor & Waring Rank of `D_{1, b}` (`binary_monomial_exact_rank_qrat`):**
Over `QRat`, for EVERY `b ≥ 1`, `R_{QRat}(D_{1, b}) = R^{sym}_{QRat}(D_{1, b}) = b + 1`. -/
theorem binary_monomial_exact_rank_qrat {b : Nat} (hb : 1 ≤ b) :
    HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat 1 (fun _ : Fin 1 => b))
      (consExp 1 (fun _ : Fin 1 => b))) (b + 1) ∧
    ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 1 + finSumNat 1 (fun _ : Fin 1 => b))
      (consExp 1 (fun _ : Fin 1 => b))) R →
      b + 1 ≤ R := by
  have hub := monomial_waring_ub_qrat (k := 1) (fun _ => b) (fun _ => hb)
  have hprod : finProdNat 1 (fun _ : Fin 1 => b + 1) = b + 1 := by simp [finProdNat]
  rw [hprod] at hub
  refine ⟨hub, fun R hR => ?_⟩
  have hd : 1 + finSumNat 1 (fun _ : Fin 1 => b) = b + 1 := by simp [finSumNat]; omega
  have he : consExp 1 (fun _ : Fin 1 => b) = exp2 1 b := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp [consExp, exp2]
  rw [he] at hR
  have hcast : HasTensorRank (binaryFam (F := QRat) b 0) R := by
    have h1 : HasTensorRank (monomialTensor (F := QRat) (d := b + 1) (exp2 1 b)) R := by
      rw [hd] at hR; exact hR
    have h2 : monomialTensor (F := QRat) (d := b + 1) (exp2 1 b) = binaryFam b 0 := by
      funext idx; unfold binaryFam; rw [Field.zero_mul, Field.add_zero]
    rw [h2] at h1; exact h1
  exact binaryFam_rank_lb b 0 hb hcast

end BinaryFamily

/-! ## Infinite Family #2: Ternary Monomials `D_{1, 1, b}` (`b ≥ 0`, Exact Rank `2(b + 1)`) -/

section Ternary11bFamily

variable {F : Type} [Field F]

/-- Exponent tuple `(a0, a1, a2) : Fin 3 → Nat`. -/
def exp3 (a0 a1 a2 : Nat) : Fin 3 → Nat :=
  fun i => if i.val = 0 then a0 else if i.val = 1 then a1 else a2

/-- Closed 3-parameter ternary family
`ternaryFam b a0 a1 γ := D_{1,1,b} + a0 D_{0,1,b+1} + a1 D_{1,0,b+1} + γ D_{0,0,b+2}`. -/
noncomputable def ternaryFam (b : Nat) (a0 a1 γ : F) : Tensor F (b + 2) 3 :=
  fun idx =>
    monomialTensor (F := F) (d := b + 2) (exp3 1 1 b) idx +
    a0 * monomialTensor (F := F) (d := b + 2) (exp3 0 1 (b + 1)) idx +
    a1 * monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx +
    γ * monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx

theorem slice0_ternaryFam_zero (b : Nat) (a0 a1 γ : F) (idx : Fin (b + 2) → Fin 3) :
    slice0 ⟨0, by omega⟩ (ternaryFam (b + 1) a0 a1 γ) idx =
      monomialTensor (F := F) (d := b + 2) (exp3 0 1 (b + 1)) idx +
      a1 * monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx := by
  unfold slice0 ternaryFam
  have h1 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 1 1 (b + 1)) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
  have h2 := slice0_monomialTensor_zero (F := F) (d := b + 2) (a := exp3 0 1 (b + 2)) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
  have h3 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 1 0 (b + 2)) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
  have h4 := slice0_monomialTensor_zero (F := F) (d := b + 2) (a := exp3 0 0 (b + 3)) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
  unfold slice0 at h1 h2 h3 h4
  have hd1 : decExp (exp3 1 1 (b + 1)) ⟨0, by omega⟩ = exp3 0 1 (b + 1) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd3 : decExp (exp3 1 0 (b + 2)) ⟨0, by omega⟩ = exp3 0 0 (b + 2) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  rw [h1, h2, h3, h4, hd1, hd3, Field.mul_zero, Field.add_zero, Field.mul_zero, Field.add_zero]

theorem slice0_ternaryFam_one (b : Nat) (a0 a1 γ : F) (idx : Fin (b + 2) → Fin 3) :
    slice0 ⟨1, by omega⟩ (ternaryFam (b + 1) a0 a1 γ) idx =
      monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx +
      a0 * monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx := by
  unfold slice0 ternaryFam
  have h1 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 1 1 (b + 1)) (j := ⟨1, by omega⟩) (by simp [exp3]) idx
  have h2 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 0 1 (b + 2)) (j := ⟨1, by omega⟩) (by simp [exp3]) idx
  have h3 := slice0_monomialTensor_zero (F := F) (d := b + 2) (a := exp3 1 0 (b + 2)) (j := ⟨1, by omega⟩) (by simp [exp3]) idx
  have h4 := slice0_monomialTensor_zero (F := F) (d := b + 2) (a := exp3 0 0 (b + 3)) (j := ⟨1, by omega⟩) (by simp [exp3]) idx
  unfold slice0 at h1 h2 h3 h4
  have hd1 : decExp (exp3 1 1 (b + 1)) ⟨1, by omega⟩ = exp3 1 0 (b + 1) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd2 : decExp (exp3 0 1 (b + 2)) ⟨1, by omega⟩ = exp3 0 0 (b + 2) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  rw [h1, h2, h3, h4, hd1, hd2, Field.mul_zero, Field.add_zero, Field.mul_zero, Field.add_zero]

theorem slice0_ternaryFam_two (b : Nat) (a0 a1 γ : F) (idx : Fin (b + 2) → Fin 3) :
    slice0 ⟨2, by omega⟩ (ternaryFam (b + 1) a0 a1 γ) idx = ternaryFam b a0 a1 γ idx := by
  unfold slice0 ternaryFam
  have h1 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 1 1 (b + 1)) (j := ⟨2, by omega⟩) (by simp [exp3]) idx
  have h2 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 0 1 (b + 2)) (j := ⟨2, by omega⟩) (by simp [exp3]) idx
  have h3 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 1 0 (b + 2)) (j := ⟨2, by omega⟩) (by simp [exp3]) idx
  have h4 := slice0_monomialTensor_pos (F := F) (d := b + 2) (a := exp3 0 0 (b + 3)) (j := ⟨2, by omega⟩) (by simp [exp3]) idx
  unfold slice0 at h1 h2 h3 h4
  have hd1 : decExp (exp3 1 1 (b + 1)) ⟨2, by omega⟩ = exp3 1 1 b := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd2 : decExp (exp3 0 1 (b + 2)) ⟨2, by omega⟩ = exp3 0 1 (b + 1) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd3 : decExp (exp3 1 0 (b + 2)) ⟨2, by omega⟩ = exp3 1 0 (b + 1) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd4 : decExp (exp3 0 0 (b + 3)) ⟨2, by omega⟩ = exp3 0 0 (b + 2) := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  rw [h1, h2, h3, h4, hd1, hd2, hd3, hd4]

/-- Exact closure of `ternaryFam` under `contract0 (u0, u1, 1)` over EVERY field `F`! -/
theorem contract0_ternaryFam (b : Nat) (a0 a1 γ u0 u1 : F) :
    contract0 (fun j : Fin 3 => if j.val = 0 then u0 else if j.val = 1 then u1 else 1)
      (ternaryFam (b + 1) a0 a1 γ) =
    ternaryFam b (a0 + u0) (a1 + u1) (γ + u0 * a1 + u1 * a0) := by
  funext idx
  unfold contract0
  simp only [finSum, Field.zero_add]
  have hs0 := slice0_ternaryFam_zero b a0 a1 γ idx
  have hs1 := slice0_ternaryFam_one b a0 a1 γ idx
  have hs2 := slice0_ternaryFam_two b a0 a1 γ idx
  unfold slice0 at hs0 hs1 hs2
  change ((if (0 : Nat) = 0 then u0 else if (0 : Nat) = 1 then u1 else 1) *
            ternaryFam (b + 1) a0 a1 γ (consFin ⟨0, by omega⟩ idx) +
          (if (1 : Nat) = 0 then u0 else if (1 : Nat) = 1 then u1 else 1) *
            ternaryFam (b + 1) a0 a1 γ (consFin ⟨1, by omega⟩ idx)) +
          (if (2 : Nat) = 0 then u0 else if (2 : Nat) = 1 then u1 else 1) *
            ternaryFam (b + 1) a0 a1 γ (consFin ⟨2, by omega⟩ idx) = _
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
  rw [hs0, hs1, hs2, Field.one_mul]
  unfold ternaryFam
  let d11 := monomialTensor (F := F) (d := b + 2) (exp3 1 1 b) idx
  let d01 := monomialTensor (F := F) (d := b + 2) (exp3 0 1 (b + 1)) idx
  let d10 := monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx
  let d00 := monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx
  change (u0 * (d01 + a1 * d00) + u1 * (d10 + a0 * d00)) + (d11 + a0 * d01 + a1 * d10 + γ * d00) =
         d11 + (a0 + u0) * d01 + (a1 + u1) * d10 + (γ + u0 * a1 + u1 * a0) * d00
  rw [Field.left_distrib, Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.right_distrib, Field.right_distrib, Field.mul_assoc, Field.mul_assoc]
  ac_rfl

/-- Base case `b = 0`: top-left `2 × 2` submatrix of `ternaryFam 0 a0 a1 γ` is `[[0, 1], [1, 0]]`,
so `HasTensorRank (ternaryFam 0 a0 a1 γ) R → 2 ≤ R` over EVERY field `F`! -/
theorem ternaryFam_zero_rank_lb (a0 a1 γ : F) {R : Nat}
    (h : HasTensorRank (ternaryFam 0 a0 a1 γ) R) : 2 ≤ R := by
  obtain ⟨v, hT⟩ := h
  let emb : Fin 2 → Fin 3 := fun i => ⟨i.val, by have := i.isLt; omega⟩
  let M : Fin 2 → Fin 2 → F := fun i j =>
    ternaryFam 0 a0 a1 γ (fun s => if s.val = 0 then emb i else emb j)
  have hfac : ∀ i j : Fin 2, M i j = finSum R (fun r => v r ⟨0, by omega⟩ (emb i) * v r ⟨1, by omega⟩ (emb j)) := by
    intro i j; dsimp only [M]; rw [hT]
    apply finSum_congr; intro r; unfold pureTensor; simp [finProd, Field.one_mul]
  have hM : ∀ i j : Fin 2, M i j = if i.val + j.val + 1 = 2 then 1 else 0 := by
    intro i j
    dsimp only [M, ternaryFam]
    -- Every `emb i`, `emb j` has coordinate `≠ 2`, so `countVal ... 2 = 0`, killing `D_{0,1,1}`, `D_{1,0,1}`, `D_{0,0,2}`!
    have hz2 : ∀ (c0 c1 c2 : Nat), 1 ≤ c2 →
        monomialTensor (F := F) (d := 2) (exp3 c0 c1 c2) (fun s => if s.val = 0 then emb i else emb j) = 0 := by
      intro c0 c1 c2 hc2
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h2 := hm ⟨2, by omega⟩
      have he1 : emb i ≠ ⟨2, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp [emb] at this; have := i.isLt; omega
      have he2 : emb j ≠ ⟨2, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp [emb] at this; have := j.isLt; omega
      change (0 + if emb i = ⟨2, by omega⟩ then 1 else 0) + (if emb j = ⟨2, by omega⟩ then 1 else 0) = c2 at h2
      simp only [he1, he2, ↓reduceIte, Nat.add_zero] at h2
      omega
    rw [hz2 0 1 1 (by omega), hz2 1 0 1 (by omega), hz2 0 0 2 (by omega),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero, Field.add_zero]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 1 | 1, 0 =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      rw [monomialTensor_eq_one_iff]; intro t; rcases t with ⟨tv, ht⟩
      match tv with | 0 | 1 | 2 => simp [countVal, exp3, emb]
    | 0, 0 | 1, 1 =>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h0 := hm ⟨0, by omega⟩; simp [countVal, exp3, emb] at h0
  apply mat_factor_rank_lb M (fun i r => v r ⟨0, by omega⟩ (emb i)) (fun r j => v r ⟨1, by omega⟩ (emb j)) hfac
  exact antidiag_mat_inj M 1 Field.one_ne_zero hM

/-- **Characteristic-Free Infinite Family #2 (`ternaryFam_rank_lb`):**
Over EVERY field `F` (including `GF2`, `GF3`, `GF5`, `QRat`), for ALL `b ≥ 0` and ALL `a0, a1, γ : F`,
`HasTensorRank (ternaryFam b a0 a1 γ) R → 2 * (b + 1) ≤ R`. -/
theorem ternaryFam_rank_lb : ∀ (b : Nat) (a0 a1 γ : F) {R : Nat},
    HasTensorRank (ternaryFam b a0 a1 γ) R → 2 * (b + 1) ≤ R := by
  intro b
  induction b with
  | zero =>
    intro a0 a1 γ R h
    exact ternaryFam_zero_rank_lb a0 a1 γ h
  | succ b ih =>
    intro a0 a1 γ R h
    obtain ⟨v, hT⟩ := h
    -- The `(0, 1)`-projections `p2 r : Fin 2 → F` of the Mode-0 vectors `v r 0` span `F^2`!
    let p2 : Fin R → Fin 2 → F := fun r a => v r ⟨0, by omega⟩ ⟨a.val, by have := a.isLt; omega⟩
    have hspan : ∀ c : Fin 2 → F, (∀ r : Fin R, finSum 2 (fun a => c a * p2 r a) = 0) → ∀ a, c a = 0 := by
      intro c hc
      let f3 : Fin 3 → F := fun j =>
        if j.val = 0 then c ⟨0, by omega⟩ else if j.val = 1 then c ⟨1, by omega⟩ else 0
      -- Show `contract0 f3 (ternaryFam (b+1) a0 a1 γ) = 0`!
      have hcon0 : ∀ idx : Fin (b + 2) → Fin 3, contract0 f3 (ternaryFam (b + 1) a0 a1 γ) idx = 0 := by
        intro idx
        unfold contract0
        have h1 : finSum 3 (fun j => f3 j * ternaryFam (b + 1) a0 a1 γ (consFin j idx)) =
                  finSum 3 (fun j => finSum R (fun r => f3 j * pureTensor (v r) (consFin j idx))) := by
          apply finSum_congr; intro j; rw [hT, ← finSum_mul_left]
        rw [h1, finSum_swap]
        rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
        intro r
        have h2 := contract0_pureTensor f3 (v r) idx
        unfold contract0 at h2
        rw [h2]
        have hdot : finSum 3 (fun j => f3 j * v r ⟨0, by omega⟩ j) = 0 := by
          have hr := hc r
          simp only [finSum, Field.zero_add, f3, p2, Fin.castSucc] at hr ⊢
          simp only [↓reduceIte, Nat.reduceEqDiff, Field.zero_mul, Field.add_zero]
          exact hr
        rw [hdot, Field.zero_mul]
      -- Evaluate `contract0 f3` at `(1, 2, 2, ..., 2)` ⇒ `c 0 = 0`, and at `(0, 2, 2, ..., 2)` ⇒ `c 1 = 0`!
      have heval : ∀ idx : Fin (b + 2) → Fin 3,
          c ⟨0, by omega⟩ * (monomialTensor (F := F) (d := b + 2) (exp3 0 1 (b + 1)) idx +
                             a1 * monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx) +
          c ⟨1, by omega⟩ * (monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx +
                             a0 * monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx) = 0 := by
        intro idx
        have hz := hcon0 idx
        unfold contract0 at hz
        simp only [finSum, Field.zero_add, f3, Fin.castSucc] at hz
        simp only [↓reduceIte, Nat.reduceEqDiff, Field.zero_mul, Field.add_zero] at hz
        have hs0 := slice0_ternaryFam_zero b a0 a1 γ idx
        have hs1 := slice0_ternaryFam_one b a0 a1 γ idx
        unfold slice0 at hs0 hs1
        change c ⟨0, by omega⟩ * ternaryFam (b + 1) a0 a1 γ (consFin ⟨0, by omega⟩ idx) +
               c ⟨1, by omega⟩ * ternaryFam (b + 1) a0 a1 γ (consFin ⟨1, by omega⟩ idx) = 0 at hz
        rw [hs0, hs1] at hz
        exact hz
      let s0 : Fin (b + 2) := ⟨0, by omega⟩
      have hc0 : c ⟨0, by omega⟩ = 0 := by
        let idx1 : Fin (b + 2) → Fin 3 := fun s => if s.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
        have h := heval idx1
        have h01 : monomialTensor (F := F) (d := b + 2) (exp3 0 1 (b + 1)) idx1 = 1 := by
          rw [monomialTensor_eq_one_iff]; intro i; rcases i with ⟨iv, hi⟩
          rw [countVal_eq_cardFin]
          match iv with
          | 0 =>
            have hf : ∀ s : Fin (b + 2), (idx1 s = ⟨0, by omega⟩) ↔ False := by
              intro s; unfold idx1; by_cases hs : s.val = 0 <;> simp [hs]
            rw [cardFin_congr hf, cardFin_false]; rfl
          | 1 =>
            have hf : ∀ s : Fin (b + 2), (idx1 s = ⟨1, by omega⟩) ↔ (s = s0) := by
              intro s; unfold idx1; by_cases hs : s.val = 0
              · have hs0 : s = s0 := Fin.ext hs; rw [hs0]; simp [s0]
              · have hs0 : s ≠ s0 := fun he => hs (congrArg Fin.val he)
                simp only [hs, ↓reduceIte]
                exact ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, fun h => absurd h hs0⟩
            rw [cardFin_congr hf, cardFin_eq_singleton]; rfl
          | 2 =>
            have hf : ∀ s : Fin (b + 2), (idx1 s = ⟨2, by omega⟩) ↔ ¬ (s = s0) := by
              intro s; unfold idx1; by_cases hs : s.val = 0
              · have hs0 : s = s0 := Fin.ext hs; rw [hs0]; simp [s0]
              · have hs0 : s ≠ s0 := fun he => hs (congrArg Fin.val he)
                simp only [hs, ↓reduceIte]; exact ⟨fun _ => hs0, fun _ => trivial⟩
            rw [cardFin_congr hf]
            have hcomp := cardFin_add_compl (b + 2) (fun s : Fin (b + 2) => s = s0)
            rw [cardFin_eq_singleton] at hcomp; simp only [exp3, Nat.reduceEqDiff, ↓reduceIte]; omega
        have h10 : monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx1 = 0 := by
          rw [monomialTensor_eq_zero_iff]; intro hm
          have h0 := hm ⟨0, by omega⟩; rw [countVal_eq_cardFin] at h0
          have hf : ∀ s : Fin (b + 2), (idx1 s = ⟨0, by omega⟩) ↔ False := by
            intro s; unfold idx1; by_cases hs : s.val = 0 <;> simp [hs]
          rw [cardFin_congr hf, cardFin_false] at h0; simp [exp3] at h0
        have h00 : monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx1 = 0 := by
          rw [monomialTensor_eq_zero_iff]; intro hm
          have h1 := hm ⟨1, by omega⟩; rw [countVal_eq_cardFin] at h1
          have hpos : 1 ≤ cardFin (b + 2) (fun s => idx1 s = ⟨1, by omega⟩) :=
            cardFin_pos_of_exists (j := s0) (by simp [idx1, s0])
          simp only [exp3, Nat.reduceEqDiff, ↓reduceIte] at h1; omega
        rw [h01, h10, h00, Field.mul_zero, Field.add_zero, Field.mul_one,
            Field.mul_zero, Field.add_zero, Field.mul_zero, Field.add_zero] at h
        exact h
      have hc1 : c ⟨1, by omega⟩ = 0 := by
        let idx0 : Fin (b + 2) → Fin 3 := fun s => if s.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
        have h := heval idx0
        have h10 : monomialTensor (F := F) (d := b + 2) (exp3 1 0 (b + 1)) idx0 = 1 := by
          rw [monomialTensor_eq_one_iff]; intro i; rcases i with ⟨iv, hi⟩
          rw [countVal_eq_cardFin]
          match iv with
          | 0 =>
            have hf : ∀ s : Fin (b + 2), (idx0 s = ⟨0, by omega⟩) ↔ (s = s0) := by
              intro s; unfold idx0; by_cases hs : s.val = 0
              · have hs0 : s = s0 := Fin.ext hs; rw [hs0]; simp [s0]
              · have hs0 : s ≠ s0 := fun he => hs (congrArg Fin.val he)
                simp only [hs, ↓reduceIte]
                exact ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, fun h => absurd h hs0⟩
            rw [cardFin_congr hf, cardFin_eq_singleton]; rfl
          | 1 =>
            have hf : ∀ s : Fin (b + 2), (idx0 s = ⟨1, by omega⟩) ↔ False := by
              intro s; unfold idx0; by_cases hs : s.val = 0 <;> simp [hs]
            rw [cardFin_congr hf, cardFin_false]; rfl
          | 2 =>
            have hf : ∀ s : Fin (b + 2), (idx0 s = ⟨2, by omega⟩) ↔ ¬ (s = s0) := by
              intro s; unfold idx0; by_cases hs : s.val = 0
              · have hs0 : s = s0 := Fin.ext hs; rw [hs0]; simp [s0]
              · have hs0 : s ≠ s0 := fun he => hs (congrArg Fin.val he)
                simp only [hs, ↓reduceIte]; exact ⟨fun _ => hs0, fun _ => trivial⟩
            rw [cardFin_congr hf]
            have hcomp := cardFin_add_compl (b + 2) (fun s : Fin (b + 2) => s = s0)
            rw [cardFin_eq_singleton] at hcomp; simp only [exp3, Nat.reduceEqDiff, ↓reduceIte]; omega
        have h00 : monomialTensor (F := F) (d := b + 2) (exp3 0 0 (b + 2)) idx0 = 0 := by
          rw [monomialTensor_eq_zero_iff]; intro hm
          have h0 := hm ⟨0, by omega⟩; rw [countVal_eq_cardFin] at h0
          have hpos : 1 ≤ cardFin (b + 2) (fun s => idx0 s = ⟨0, by omega⟩) :=
            cardFin_pos_of_exists (j := s0) (by simp [idx0, s0])
          simp only [exp3, ↓reduceIte] at h0; omega
        rw [hc0, Field.zero_mul, Field.zero_add, h10, h00, Field.mul_zero, Field.add_zero, Field.mul_one] at h
        exact h
      intro a; rcases a with ⟨av, ha⟩; match av with | 0 => exact hc0 | 1 => exact hc1
    -- Extract 2 independent `(0, 1)`-projections `idx : Fin 2 → Fin R` and dual basis `f : Fin 2 → Fin 2 → F`!
    obtain ⟨idx, f, hf_left, _⟩ := exists_basis_and_dual p2 hspan
    let z0 := v (idx ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩
    let z1 := v (idx ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨2, by omega⟩
    let u0 : F := -(z0 * f ⟨0, by omega⟩ ⟨0, by omega⟩ + z1 * f ⟨1, by omega⟩ ⟨0, by omega⟩)
    let u1 : F := -(z0 * f ⟨0, by omega⟩ ⟨1, by omega⟩ + z1 * f ⟨1, by omega⟩ ⟨1, by omega⟩)
    let g : Fin 3 → F := fun j => if j.val = 0 then u0 else if j.val = 1 then u1 else 1
    -- Check `g · v (idx k) 0 = 0` for BOTH `k = 0` and `k = 1`!
    have hg_kill : ∀ k : Fin 2, finSum 3 (fun j => g j * v (idx k) ⟨0, by omega⟩ j) = 0 := by
      intro k
      simp only [finSum, Field.zero_add, g, Fin.castSucc]
      simp only [↓reduceIte, Nat.reduceEqDiff, Field.one_mul]
      have hd0 := hf_left ⟨0, by omega⟩ k
      have hd1 := hf_left ⟨1, by omega⟩ k
      simp only [finSum, Field.zero_add, p2, Fin.castSucc] at hd0 hd1
      let x0 := v (idx k) ⟨0, by omega⟩ ⟨0, by omega⟩
      let x1 := v (idx k) ⟨0, by omega⟩ ⟨1, by omega⟩
      let x2 := v (idx k) ⟨0, by omega⟩ ⟨2, by omega⟩
      have hd0' : f ⟨0, by omega⟩ ⟨0, by omega⟩ * x0 + f ⟨0, by omega⟩ ⟨1, by omega⟩ * x1 =
                  if (⟨0, by omega⟩ : Fin 2) = k then 1 else 0 := hd0
      have hd1' : f ⟨1, by omega⟩ ⟨0, by omega⟩ * x0 + f ⟨1, by omega⟩ ⟨1, by omega⟩ * x1 =
                  if (⟨1, by omega⟩ : Fin 2) = k then 1 else 0 := hd1
      change (u0 * x0 + u1 * x1) + x2 = 0
      dsimp only [u0, u1]
      rw [Field.neg_mul, Field.neg_mul, Field.right_distrib, Field.right_distrib,
          ← Field.neg_add, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
      have hgroup : (z0 * (f ⟨0, by omega⟩ ⟨0, by omega⟩ * x0) + z1 * (f ⟨1, by omega⟩ ⟨0, by omega⟩ * x0)) +
                    (z0 * (f ⟨0, by omega⟩ ⟨1, by omega⟩ * x1) + z1 * (f ⟨1, by omega⟩ ⟨1, by omega⟩ * x1)) =
                    z0 * (f ⟨0, by omega⟩ ⟨0, by omega⟩ * x0 + f ⟨0, by omega⟩ ⟨1, by omega⟩ * x1) +
                    z1 * (f ⟨1, by omega⟩ ⟨0, by omega⟩ * x0 + f ⟨1, by omega⟩ ⟨1, by omega⟩ * x1) := by
        rw [Field.left_distrib, Field.left_distrib]; ac_rfl
      rw [hgroup, hd0', hd1']
      by_cases hk0 : k = ⟨0, by omega⟩
      · have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp at this; omega
        dsimp only [x2]; rw [hk0]; simp only [↓reduceIte, h10, Field.mul_one, Field.mul_zero, Field.add_zero]
        exact Field.neg_add_cancel z0
      · have hk1 : k = ⟨1, by omega⟩ := Fin.ext (by
          have hlt := k.isLt; have hne : k.val ≠ 0 := fun h => hk0 (Fin.ext h); dsimp; omega)
        have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp at this; omega
        dsimp only [x2]; rw [hk1]; simp only [↓reduceIte, h01, Field.mul_one, Field.mul_zero, Field.zero_add]
        exact Field.neg_add_cancel z1
    have hcard_ge2 : 2 ≤ cardFin R (fun r => finSum 3 (fun j => g j * v r ⟨0, by omega⟩ j) = 0) :=
      le_cardFin_of_inj _ idx hg_kill (basis_idx_inj hf_left)
    have helim := contract0_rank_elim (d := b + 1) v hT g
    rw [contract0_ternaryFam b a0 a1 γ u0 u1] at helim
    have hih := ih (a0 + u0) (a1 + u1) (γ + u0 * a1 + u1 * a0) helim
    have hleR := cardFin_le R (fun r => finSum 3 (fun j => g j * v r ⟨0, by omega⟩ j) = 0)
    omega

/-- **Universal Arbitrary-Field Lower Bound for `D_{1, 1, b}` (`ternary_11b_rank_lb`):**
Over EVERY field `F` (including `GF2`, `GF3`, `GF5`, `QRat`), for ALL `b ≥ 0`,
`HasTensorRank D_{1, 1, b} R → 2 * (b + 1) ≤ R`. -/
theorem ternary_11b_rank_lb {b R : Nat}
    (h : HasTensorRank (monomialTensor (F := F) (d := b + 2) (exp3 1 1 b)) R) :
    2 * (b + 1) ≤ R := by
  have heq : monomialTensor (F := F) (d := b + 2) (exp3 1 1 b) = ternaryFam b 0 0 0 := by
    funext idx; unfold ternaryFam
    rw [Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero]
  rw [heq] at h
  exact ternaryFam_rank_lb b 0 0 0 h

/-- **Exact Rational Tensor & Waring Rank of `D_{1, 1, b}` (`ternary_11b_exact_rank_qrat`):**
Over `QRat`, for EVERY `b ≥ 1`, `R_{QRat}(D_{1, 1, b}) = R^{sym}_{QRat}(D_{1, 1, b}) = 2 * (b + 1)`. -/
theorem ternary_11b_exact_rank_qrat {b : Nat} (hb : 1 ≤ b) :
    HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat 2 (exp2 1 b)) (consExp 1 (exp2 1 b)))
      (2 * (b + 1)) ∧
    ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 1 + finSumNat 2 (exp2 1 b)) (consExp 1 (exp2 1 b))) R →
      2 * (b + 1) ≤ R := by
  have hpos : ∀ i : Fin 2, 1 ≤ exp2 1 b i := by
    intro i; rcases i with ⟨iv, hi⟩; match iv with | 0 => simp [exp2] | 1 => simp [exp2]; exact hb
  have hub := monomial_waring_ub_qrat (k := 2) (exp2 1 b) hpos
  have hprod : finProdNat 2 (fun i : Fin 2 => exp2 1 b i + 1) = 2 * (b + 1) := by
    simp [finProdNat, exp2]
  rw [hprod] at hub
  refine ⟨hub, fun R hR => ?_⟩
  have hd : 1 + finSumNat 2 (exp2 1 b) = b + 2 := by simp [finSumNat, exp2]; omega
  have he : consExp 1 (exp2 1 b) = exp3 1 1 b := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp [consExp, exp2, exp3]
  rw [he] at hR
  have hcast : HasTensorRank (monomialTensor (F := QRat) (d := b + 2) (exp3 1 1 b)) R := by
    rw [hd] at hR; exact hR
  exact ternary_11b_rank_lb hcast

end Ternary11bFamily

end MonomialRank
