import MonomialRank.FlatteningPlusTwo
import MonomialRank.InfiniteFamilies

/-!
# Exact Order-4 Slice Flattening Rank Lower Bounds for `D_{1,2,2}`, `D_{1,1,1,2}`, and `D_{1,2,3}`

Pure-`Init` Lean `4.37.0` slice rank lower bounds for `MonomialRank`, proved via `even_flattening_plus_two`
and direct denominator-free Gaussian elimination on `M_5(c)` (`D_{1,2,2}` and `D_{1,2,3}`) and
`M_7(c)` (`D_{1,1,1,2}`):

1. `slice122 c0 c1 c2 = contract0 (c0, c1, c2) D_{1,2,2}`:
   - `c0*c1*c2 ≠ 0` (`char ≠ 3`) ⇒ rank `≥ 7` (`M_5` injective, `3 c0 c1 c2 x_4 = 0`)
   - `c1 ≠ 0 ∨ c2 ≠ 0` ⇒ rank `≥ 6` (`4 × 4` anti-triangular submatrix)
   - `c0 ≠ 0` ⇒ rank `≥ 3` (`3 × 3` anti-diagonal submatrix)
2. `slice1112 c0 c1 c2 c3 = contract0 (c0, c1, c2, c3) D_{1,1,1,2}`:
   - `c0*c1*c2*c3 ≠ 0` (`char ∉ {2, 3}`) ⇒ rank `≥ 9` (`M_7` injective, `6 c0 c1 c2 x_6 = 0`)
   - `c3 ≠ 0` ⇒ rank `≥ 8` (`6 × 6` triangular submatrix)
   - `c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0` ⇒ rank `≥ 6` (`4 × 4` anti-diagonal submatrix, pivot `1/2/0`)
3. `slice123 c1 c2 c3 c4 c5 = contract01 g D_{1,2,3}`:
   - `c5 ≠ 0 ∧ Q123 c1 c2 c3 c4 c5 ≠ 0` ⇒ rank `≥ 7` (`M_5` injective, `Q123(c) x_4 = 0`)
   - `c4 ≠ 0 ∨ c5 ≠ 0` ⇒ rank `≥ 6`
   - `c4 = c5 = 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0` ⇒ rank `≥ 5`
   - `c4 = c5 = 0 ∧ (c3 ≠ 0 ∨ (c2 = 0 ∧ c1 ≠ 0))` ⇒ rank `≥ 4`
   - `c4 = c5 = c3 = 0 ∧ c2 ≠ 0` ⇒ rank `≥ 3`
-/

namespace MonomialRank

section Helpers

variable {F : Type} [Field F]

def exp4 (a0 a1 a2 a3 : Nat) : Fin 4 → Nat :=
  fun i => if i.val = 0 then a0 else if i.val = 1 then a1 else if i.val = 2 then a2 else a3

theorem finSum_2 (f : Fin 2 → F) :
    finSum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

theorem finSum_3 (f : Fin 3 → F) :
    finSum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

theorem finSum_4 (f : Fin 4 → F) :
    finSum 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

theorem finSum_5 (f : Fin 5 → F) :
    finSum 5 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

theorem finSum_6 (f : Fin 6 → F) :
    finSum 6 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

theorem finSum_7 (f : Fin 7 → F) :
    finSum 7 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

private theorem monomial_eq_ite {d n : Nat} (a : Fin n → Nat) (idx : Fin d → Fin n)
    (P : Prop) [Decidable P] (hiff : (∀ i : Fin n, countVal idx i = a i) ↔ P) :
    monomialTensor (F := F) a idx = if P then 1 else 0 := by
  by_cases hc : P
  · simp only [hc, ↓reduceIte]; exact (monomialTensor_eq_one_iff _ _).mpr (hiff.mpr hc)
  · simp only [hc, ↓reduceIte]; exact (monomialTensor_eq_zero_iff _ _).mpr (fun hall => hc (hiff.mp hall))

/-- Decidable evaluator for `monomialTensor (d := 2 + 2) (exp3 a0 a1 a2)` on `(pair2 x y ‖ pair2 z w)`. -/
theorem eval_D3_ite (a0 a1 a2 : Nat) (x y z w : Fin 3) :
    monomialTensor (F := F) (d := 2 + 2) (exp3 a0 a1 a2) (appendFin (pair2 x y) (pair2 z w)) =
      if ((if x.val = 0 then 1 else 0) + (if y.val = 0 then 1 else 0) +
          (if z.val = 0 then 1 else 0) + (if w.val = 0 then 1 else 0) = a0) ∧
         ((if x.val = 1 then 1 else 0) + (if y.val = 1 then 1 else 0) +
          (if z.val = 1 then 1 else 0) + (if w.val = 1 then 1 else 0) = a1) ∧
         ((if x.val = 2 then 1 else 0) + (if y.val = 2 then 1 else 0) +
          (if z.val = 2 then 1 else 0) + (if w.val = 2 then 1 else 0) = a2)
      then 1 else 0 := by
  have heq : ∀ (u : Fin 3) (k : Nat) (hk : k < 3), (u = ⟨k, hk⟩) ↔ (u.val = k) := by
    intro u k hk; constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  have hiff : (∀ i : Fin 3, countVal (appendFin (pair2 x y) (pair2 z w)) i = exp3 a0 a1 a2 i) ↔
      (((if x.val = 0 then 1 else 0) + (if y.val = 0 then 1 else 0) +
        (if z.val = 0 then 1 else 0) + (if w.val = 0 then 1 else 0) = a0) ∧
       ((if x.val = 1 then 1 else 0) + (if y.val = 1 then 1 else 0) +
        (if z.val = 1 then 1 else 0) + (if w.val = 1 then 1 else 0) = a1) ∧
       ((if x.val = 2 then 1 else 0) + (if y.val = 2 then 1 else 0) +
        (if z.val = 2 then 1 else 0) + (if w.val = 2 then 1 else 0) = a2)) := by
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have h := hall ⟨0, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp3, ↓reduceIte, heq x 0 (by omega), heq y 0 (by omega), heq z 0 (by omega), heq w 0 (by omega)] at h
        omega
      · have h := hall ⟨1, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp3, ↓reduceIte, Nat.reduceEqDiff, heq x 1 (by omega), heq y 1 (by omega), heq z 1 (by omega), heq w 1 (by omega)] at h
        omega
      · have h := hall ⟨2, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp3, ↓reduceIte, Nat.reduceEqDiff, heq x 2 (by omega), heq y 2 (by omega), heq z 2 (by omega), heq w 2 (by omega)] at h
        omega
    · rintro ⟨h0, h1, h2⟩ i
      rw [countVal_appendFin, countVal_pair2, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with
      | 0 => simp only [exp3, ↓reduceIte, heq x 0 (by omega), heq y 0 (by omega), heq z 0 (by omega), heq w 0 (by omega)]; omega
      | 1 => simp only [exp3, ↓reduceIte, Nat.reduceEqDiff, heq x 1 (by omega), heq y 1 (by omega), heq z 1 (by omega), heq w 1 (by omega)]; omega
      | 2 => simp only [exp3, ↓reduceIte, Nat.reduceEqDiff, heq x 2 (by omega), heq y 2 (by omega), heq z 2 (by omega), heq w 2 (by omega)]; omega
  exact monomial_eq_ite _ _ _ hiff

/-- Decidable evaluator for `monomialTensor (d := 2 + 2) (exp4 a0 a1 a2 a3)` on `(pair2 x y ‖ pair2 z w)`. -/
theorem eval_D4_ite (a0 a1 a2 a3 : Nat) (x y z w : Fin 4) :
    monomialTensor (F := F) (d := 2 + 2) (exp4 a0 a1 a2 a3) (appendFin (pair2 x y) (pair2 z w)) =
      if ((if x.val = 0 then 1 else 0) + (if y.val = 0 then 1 else 0) +
          (if z.val = 0 then 1 else 0) + (if w.val = 0 then 1 else 0) = a0) ∧
         ((if x.val = 1 then 1 else 0) + (if y.val = 1 then 1 else 0) +
          (if z.val = 1 then 1 else 0) + (if w.val = 1 then 1 else 0) = a1) ∧
         ((if x.val = 2 then 1 else 0) + (if y.val = 2 then 1 else 0) +
          (if z.val = 2 then 1 else 0) + (if w.val = 2 then 1 else 0) = a2) ∧
         ((if x.val = 3 then 1 else 0) + (if y.val = 3 then 1 else 0) +
          (if z.val = 3 then 1 else 0) + (if w.val = 3 then 1 else 0) = a3)
      then 1 else 0 := by
  have heq : ∀ (u : Fin 4) (k : Nat) (hk : k < 4), (u = ⟨k, hk⟩) ↔ (u.val = k) := by
    intro u k hk; constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  have hiff : (∀ i : Fin 4, countVal (appendFin (pair2 x y) (pair2 z w)) i = exp4 a0 a1 a2 a3 i) ↔
      (((if x.val = 0 then 1 else 0) + (if y.val = 0 then 1 else 0) +
        (if z.val = 0 then 1 else 0) + (if w.val = 0 then 1 else 0) = a0) ∧
       ((if x.val = 1 then 1 else 0) + (if y.val = 1 then 1 else 0) +
        (if z.val = 1 then 1 else 0) + (if w.val = 1 then 1 else 0) = a1) ∧
       ((if x.val = 2 then 1 else 0) + (if y.val = 2 then 1 else 0) +
        (if z.val = 2 then 1 else 0) + (if w.val = 2 then 1 else 0) = a2) ∧
       ((if x.val = 3 then 1 else 0) + (if y.val = 3 then 1 else 0) +
        (if z.val = 3 then 1 else 0) + (if w.val = 3 then 1 else 0) = a3)) := by
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hall ⟨0, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp4, ↓reduceIte, heq x 0 (by omega), heq y 0 (by omega), heq z 0 (by omega), heq w 0 (by omega)] at h
        omega
      · have h := hall ⟨1, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 1 (by omega), heq y 1 (by omega), heq z 1 (by omega), heq w 1 (by omega)] at h
        omega
      · have h := hall ⟨2, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 2 (by omega), heq y 2 (by omega), heq z 2 (by omega), heq w 2 (by omega)] at h
        omega
      · have h := hall ⟨3, by omega⟩
        rw [countVal_appendFin, countVal_pair2, countVal_pair2] at h
        simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 3 (by omega), heq y 3 (by omega), heq z 3 (by omega), heq w 3 (by omega)] at h
        omega
    · rintro ⟨h0, h1, h2, h3⟩ i
      rw [countVal_appendFin, countVal_pair2, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with
      | 0 => simp only [exp4, ↓reduceIte, heq x 0 (by omega), heq y 0 (by omega), heq z 0 (by omega), heq w 0 (by omega)]; omega
      | 1 => simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 1 (by omega), heq y 1 (by omega), heq z 1 (by omega), heq w 1 (by omega)]; omega
      | 2 => simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 2 (by omega), heq y 2 (by omega), heq z 2 (by omega), heq w 2 (by omega)]; omega
      | 3 => simp only [exp4, ↓reduceIte, Nat.reduceEqDiff, heq x 3 (by omega), heq y 3 (by omega), heq z 3 (by omega), heq w 3 (by omega)]; omega
  exact monomial_eq_ite _ _ _ hiff

/-- Standard 5-element basis of `Sym^2(F^3) \ {e_0^2}`: `(0,1), (0,2), (1,1), (1,2), (2,2)`. -/
def B5_3 : Fin 5 → Fin 2 → Fin 3 := fun i =>
  match i.val with
  | 0 => pair2 ⟨0, by omega⟩ ⟨1, by omega⟩
  | 1 => pair2 ⟨0, by omega⟩ ⟨2, by omega⟩
  | 2 => pair2 ⟨1, by omega⟩ ⟨1, by omega⟩
  | 3 => pair2 ⟨1, by omega⟩ ⟨2, by omega⟩
  | _ => pair2 ⟨2, by omega⟩ ⟨2, by omega⟩

/-- Standard 7-element basis of `Sym^2(F^4) \ {e_0^2, e_1^2, e_2^2}`:
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3), (3,3)`. -/
def B7_4 : Fin 7 → Fin 2 → Fin 4 := fun i =>
  match i.val with
  | 0 => pair2 ⟨0, by omega⟩ ⟨1, by omega⟩
  | 1 => pair2 ⟨0, by omega⟩ ⟨2, by omega⟩
  | 2 => pair2 ⟨0, by omega⟩ ⟨3, by omega⟩
  | 3 => pair2 ⟨1, by omega⟩ ⟨2, by omega⟩
  | 4 => pair2 ⟨1, by omega⟩ ⟨3, by omega⟩
  | 5 => pair2 ⟨2, by omega⟩ ⟨3, by omega⟩
  | _ => pair2 ⟨3, by omega⟩ ⟨3, by omega⟩

end Helpers

/-! ## 1. `D_{1, 2, 2}` Mode-0 Slice Ranks (`slice122`) -/

section Slice122

variable {F : Type} [Field F]

noncomputable def slice122 (c0 c1 c2 : F) : Tensor F (2 + 2) 3 :=
  fun idx =>
    c0 * monomialTensor (F := F) (d := 2 + 2) (exp3 0 2 2) idx +
    c1 * monomialTensor (F := F) (d := 2 + 2) (exp3 1 1 2) idx +
    c2 * monomialTensor (F := F) (d := 2 + 2) (exp3 1 2 1) idx

theorem contract0_D122 (f : Fin 3 → F) :
    contract0 f (monomialTensor (F := F) (d := 5) (exp3 1 2 2)) =
    slice122 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) := by
  funext idx; unfold contract0 slice122
  rw [finSum_3]
  have h0 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp3 1 2 2) (j := ⟨0, by omega⟩) (by simp [exp3]) idx
  have h1 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp3 1 2 2) (j := ⟨1, by omega⟩) (by simp [exp3]) idx
  have h2 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp3 1 2 2) (j := ⟨2, by omega⟩) (by simp [exp3]) idx
  unfold slice0 at h0 h1 h2
  have hd0 : decExp (exp3 1 2 2) ⟨0, by omega⟩ = exp3 0 2 2 := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd1 : decExp (exp3 1 2 2) ⟨1, by omega⟩ = exp3 1 1 2 := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  have hd2 : decExp (exp3 1 2 2) ⟨2, by omega⟩ = exp3 1 2 1 := by
    funext i; unfold decExp exp3; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp
  rw [h0, h1, h2, hd0, hd1, hd2]

/-- Explicit `5 × 5` matrix entries of `slice122 c0 c1 c2` on `B5_3 × B5_3`. -/
def mat122 (c0 c1 c2 : F) (i j : Fin 5) : F :=
  match i.val, j.val with
  | 0, 3 => c2 | 0, 4 => c1
  | 1, 2 => c2 | 1, 3 => c1
  | 2, 1 => c2 | 2, 4 => c0
  | 3, 0 => c2 | 3, 1 => c1 | 3, 3 => c0
  | 4, 0 => c1 | 4, 2 => c0
  | _, _ => 0

theorem slice122_B5_eq (c0 c1 c2 : F) (i j : Fin 5) :
    slice122 c0 c1 c2 (appendFin (B5_3 i) (B5_3 j)) = mat122 c0 c1 c2 i j := by
  unfold slice122 mat122 B5_3
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
    simp only [eval_D3_ite, Nat.reduceAdd, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
               Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero]

private theorem slice122_k2_hyps (c0 c1 c2 : F) (hnz : c1 ≠ 0 ∨ c2 ≠ 0) :
    (∀ β, slice122 c0 c1 c2 (appendFin (fun _ => ⟨0, by omega⟩) β) = 0) ∧
    (∀ α, slice122 c0 c1 c2 (appendFin α (fun _ => ⟨0, by omega⟩)) = 0) ∧
    (∀ s1 s2 j β, slice122 c0 c1 c2 (appendFin (oneVar ⟨0, by omega⟩ s1 j) β) =
                  slice122 c0 c1 c2 (appendFin (oneVar ⟨0, by omega⟩ s2 j) β)) ∧
    (∀ α s1 s2 j, slice122 c0 c1 c2 (appendFin α (oneVar ⟨0, by omega⟩ s1 j)) =
                  slice122 c0 c1 c2 (appendFin α (oneVar ⟨0, by omega⟩ s2 j))) ∧
    (∃ s j β, slice122 c0 c1 c2 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0) ∧
    (∃ α s j, slice122 c0 c1 c2 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β; unfold slice122
    rw [monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero]
  · intro α; unfold slice122
    rw [monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero]
  · intro s1 s2 j β; unfold slice122
    rw [monomialTensor_appendFin_oneVar_sym_L (exp3 0 2 2) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 1 1 2) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 1 2 1) ⟨0, by omega⟩ s1 s2 j β]
  · intro α s1 s2 j; unfold slice122
    rw [monomialTensor_appendFin_oneVar_sym_R (exp3 0 2 2) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 1 1 2) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 1 2 1) α ⟨0, by omega⟩ s1 s2 j]
  · rcases hnz with hc1 | hc2
    · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B5_3 ⟨4, by omega⟩, ?_⟩
      have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
        funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
      rw [h1, slice122_B5_eq]; exact hc1
    · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B5_3 ⟨3, by omega⟩, ?_⟩
      have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
        funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
      rw [h1, slice122_B5_eq]; exact hc2
  · rcases hnz with hc1 | hc2
    · refine ⟨B5_3 ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
      have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
        funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
      rw [h1, slice122_B5_eq]; exact hc1
    · refine ⟨B5_3 ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
      have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
        funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
      rw [h1, slice122_B5_eq]; exact hc2

/-- **`slice122_rank_ge_7`:** Over every field with `char ≠ 3`, `c0*c1*c2 ≠ 0 ⇒ R_F(slice122) ≥ 7`. -/
theorem slice122_rank_ge_7 (h3 : Field.ofNat (F := F) 3 ≠ 0) {c0 c1 c2 : F}
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice122 c0 c1 c2) R) : 7 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs, hLnz, hRnz⟩ := slice122_k2_hyps c0 c1 c2 (Or.inl hc1)
  apply even_flattening_plus_two (F := F) (k := 2) (m := 5) (by omega) ⟨0, by omega⟩ (slice122 c0 c1 c2) B5_3 B5_3
    _ hL0 hR0 hLs hRs hLnz hRnz hR
  intro x hx
  have hrow : ∀ i : Fin 5, finSum 5 (fun j => mat122 c0 c1 c2 i j * x j) = 0 := fun i => by
    have h := hx i
    rw [finSum_congr (fun j => by rw [slice122_B5_eq])] at h
    exact h
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩; let x4 := x ⟨4, by omega⟩
  have r0 : c2 * x3 + c1 * x4 = 0 := by
    have h := hrow ⟨0, by omega⟩; rw [finSum_5] at h
    simp only [mat122, Field.zero_mul, Field.zero_add] at h; exact h
  have r1 : c2 * x2 + c1 * x3 = 0 := by
    have h := hrow ⟨1, by omega⟩; rw [finSum_5] at h
    simp only [mat122, Field.zero_mul, Field.zero_add, Field.add_zero] at h; exact h
  have r2 : c2 * x1 + c0 * x4 = 0 := by
    have h := hrow ⟨2, by omega⟩; rw [finSum_5] at h
    simp only [mat122, Field.zero_mul, Field.zero_add, Field.add_zero] at h; exact h
  have r3 : c2 * x0 + c1 * x1 + c0 * x3 = 0 := by
    have h := hrow ⟨3, by omega⟩; rw [finSum_5] at h
    simp only [mat122, Field.zero_mul, Field.add_zero] at h; exact h
  have r4 : c1 * x0 + c0 * x2 = 0 := by
    have h := hrow ⟨4, by omega⟩; rw [finSum_5] at h
    simp only [mat122, Field.zero_mul, Field.add_zero] at h; exact h
  -- Direct denominator-free elimination:
  have e3 : c2 * x3 = -(c1 * x4) := Field.neg_unique (by rw [Field.add_comm]; exact r0)
  have e1 : c2 * x1 = -(c0 * x4) := Field.neg_unique (by rw [Field.add_comm]; exact r2)
  have e2 : (c2 * c2) * x2 = (c1 * c1) * x4 := by
    have h := congrArg (fun z => c2 * z) r1
    rw [Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c2 * (c1 * x3) = c1 * (c2 * x3) by ac_rfl, e3, Field.mul_neg] at h
    rw [Field.add_comm] at h
    have hn := Field.neg_unique h
    rw [Field.neg_neg] at hn; rw [hn]; ac_rfl
  have e0 : (c2 * c2) * x0 = -(c0 * c1 * x4) := by
    have h := congrArg (fun z => (c2 * c2) * z) r4
    rw [Field.left_distrib, Field.mul_zero, show (c2 * c2) * (c0 * x2) = c0 * ((c2 * c2) * x2) by ac_rfl,
        e2, show (c2 * c2) * (c1 * x0) = c1 * ((c2 * c2) * x0) by ac_rfl,
        show c0 * ((c1 * c1) * x4) = c1 * (c0 * c1 * x4) by ac_rfl, ← Field.left_distrib] at h
    rcases Field.mul_eq_zero h with hz | hz
    · exact absurd hz hc1
    · exact Field.neg_unique (by rw [Field.add_comm]; exact hz)
  have e4 : Field.ofNat 3 * c0 * c1 * c2 * x4 = 0 := by
    have h := congrArg (fun z => (c2 * c2) * z) r3
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero,
        show (c2 * c2) * (c2 * x0) = c2 * ((c2 * c2) * x0) by ac_rfl,
        show (c2 * c2) * (c1 * x1) = (c1 * c2) * (c2 * x1) by ac_rfl,
        show (c2 * c2) * (c0 * x3) = (c0 * c2) * (c2 * x3) by ac_rfl,
        e0, e1, e3, Field.mul_neg, Field.mul_neg, Field.mul_neg] at h
    have hterm : c2 * (c0 * c1 * x4) = c0 * c1 * c2 * x4 := by ac_rfl
    have hterm2 : (c1 * c2) * (c0 * x4) = c0 * c1 * c2 * x4 := by ac_rfl
    have hterm3 : (c0 * c2) * (c1 * x4) = c0 * c1 * c2 * x4 := by ac_rfl
    rw [hterm, hterm2, hterm3, ← Field.neg_add, ← Field.neg_add, Field.neg_eq_zero_iff] at h
    have h3s : Field.ofNat (F := F) 3 = (1 + 1) + 1 := by simp [Field.ofNat, Field.zero_add]
    have hsum : Field.ofNat 3 * c0 * c1 * c2 * x4 =
                (c0 * c1 * c2 * x4 + c0 * c1 * c2 * x4) + c0 * c1 * c2 * x4 := by
      have h1 : Field.ofNat 3 * c0 * c1 * c2 * x4 = Field.ofNat 3 * (c0 * c1 * c2 * x4) := by ac_rfl
      rw [h1, h3s, Field.right_distrib, Field.right_distrib, Field.one_mul]
    rw [hsum]; exact h
  have hcoef : Field.ofNat (F := F) 3 * c0 * c1 * c2 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero h3 hc0) hc1) hc2
  have hx4 : x4 = 0 := by rcases Field.mul_eq_zero e4 with hz | hz; exact absurd hz hcoef; exact hz
  have hx3 : x3 = 0 := by rw [hx4, Field.mul_zero, Field.neg_zero] at e3; rcases Field.mul_eq_zero e3 with hz | hz; exact absurd hz hc2; exact hz
  have hx1 : x1 = 0 := by rw [hx4, Field.mul_zero, Field.neg_zero] at e1; rcases Field.mul_eq_zero e1 with hz | hz; exact absurd hz hc2; exact hz
  have hx2 : x2 = 0 := by rw [hx4, Field.mul_zero] at e2; rcases Field.mul_eq_zero e2 with hz | hz; exact absurd hz (Field.mul_ne_zero hc2 hc2); exact hz
  have hx0 : x0 = 0 := by rw [hx4, Field.mul_zero, Field.neg_zero] at e0; rcases Field.mul_eq_zero e0 with hz | hz; exact absurd hz (Field.mul_ne_zero hc2 hc2); exact hz
  intro j; rcases j with ⟨jv, hj⟩
  match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3 | 4 => exact hx4

/-- **`slice122_rank_ge_6`:** Over EVERY field `F`, `(c1 ≠ 0 ∨ c2 ≠ 0) ⇒ R_F(slice122 c0 c1 c2) ≥ 6`. -/
theorem slice122_rank_ge_6 {c0 c1 c2 : F} (h : c1 ≠ 0 ∨ c2 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice122 c0 c1 c2) R) : 6 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs, hLnz, hRnz⟩ := slice122_k2_hyps c0 c1 c2 h
  by_cases hc2 : c2 ≠ 0
  · let sub : Fin 4 → Fin 5 := fun i => ⟨i.val, by have := i.isLt; omega⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨0, by omega⟩ (slice122 c0 c1 c2)
      (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    intro x hx
    have hrow : ∀ i : Fin 4, finSum 4 (fun j => mat122 c0 c1 c2 (sub i) (sub j) * x j) = 0 := fun i => by
      have h' := hx i; rw [finSum_congr (fun j => by rw [slice122_B5_eq])] at h'; exact h'
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩
    let x2 := x ⟨2, by omega⟩; let x3 := x ⟨3, by omega⟩
    have r0 : c2 * x3 = 0 := by
      have h' := hrow ⟨0, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx3 : x3 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc2; exact hz
    have r1 : c2 * x2 + c1 * x3 = 0 := by
      have h' := hrow ⟨1, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx2 : x2 = 0 := by
      rw [hx3, Field.mul_zero, Field.add_zero] at r1
      rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc2; exact hz
    have r2 : c2 * x1 = 0 := by
      have h' := hrow ⟨2, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
    have hx1 : x1 = 0 := by rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc2; exact hz
    have r3 : c2 * x0 + c1 * x1 + c0 * x3 = 0 := by
      have h' := hrow ⟨3, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.add_zero] at h'; exact h'
    have hx0 : x0 = 0 := by
      rw [hx1, hx3, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r3
      rcases Field.mul_eq_zero r3 with hz | hz; exact absurd hz hc2; exact hz
    intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3
  · have hc20 : c2 = 0 := Classical.byContradiction hc2
    have hc1 : c1 ≠ 0 := by rcases h with h1 | h2; exact h1; exact absurd h2 hc2
    let sub : Fin 4 → Fin 5 := fun i =>
      match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨3, by omega⟩ | _ => ⟨4, by omega⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨0, by omega⟩ (slice122 c0 c1 c2)
      (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    intro x hx
    have hrow : ∀ i : Fin 4, finSum 4 (fun j => mat122 c0 c1 c2 (sub i) (sub j) * x j) = 0 := fun i => by
      have h' := hx i; rw [finSum_congr (fun j => by rw [slice122_B5_eq])] at h'; exact h'
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩
    let x2 := x ⟨2, by omega⟩; let x3 := x ⟨3, by omega⟩
    have r0 : c1 * x3 = 0 := by
      have h' := hrow ⟨0, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, hc20, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx3 : x3 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc1; exact hz
    have r1 : c1 * x2 = 0 := by
      have h' := hrow ⟨1, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
    have hx2 : x2 = 0 := by rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc1; exact hz
    have r2 : c1 * x1 + c0 * x2 = 0 := by
      have h' := hrow ⟨2, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, hc20, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
    have hx1 : x1 = 0 := by
      rw [hx2, Field.mul_zero, Field.add_zero] at r2
      rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc1; exact hz
    have r3 : c1 * x0 = 0 := by
      have h' := hrow ⟨3, by omega⟩; rw [finSum_4] at h'
      simp only [sub, mat122, Field.zero_mul, Field.add_zero] at h'; exact h'
    have hx0 : x0 = 0 := by rcases Field.mul_eq_zero r3 with hz | hz; exact absurd hz hc1; exact hz
    intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3

/-- **`slice122_rank_ge_3`:** Over EVERY field `F`, `c0 ≠ 0 ⇒ R_F(slice122 c0 0 0) ≥ 3`. -/
theorem slice122_rank_ge_3 {c0 : F} (hc0 : c0 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice122 c0 0 0) R) : 3 ≤ R := by
  obtain ⟨v, hT⟩ := hR
  let sub : Fin 3 → Fin 5 := fun i => ⟨i.val + 2, by have := i.isLt; omega⟩
  let M : Fin 3 → Fin 3 → F := fun i j => slice122 c0 0 0 (appendFin (B5_3 (sub i)) (B5_3 (sub j)))
  apply mat_factor_rank_lb M
    (fun i r => pureTensor (fun s : Fin 2 => v r ⟨s.val, by have := s.isLt; omega⟩) (B5_3 (sub i)))
    (fun r j => pureTensor (fun s : Fin 2 => v r ⟨2 + s.val, by have := s.isLt; omega⟩) (B5_3 (sub j)))
    (fun i j => by
      dsimp only [M]; rw [hT]; apply finSum_congr; intro r; exact pureTensor_appendFin (v r) _ _)
  apply antidiag_mat_inj M c0 hc0
  intro i j; dsimp only [M]; rw [slice122_B5_eq]
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [sub, mat122]

end Slice122

/-! ## 2. `D_{1, 1, 1, 2}` Mode-0 Slice Ranks (`slice1112`) -/

section Slice1112

variable {F : Type} [Field F]

noncomputable def slice1112 (c0 c1 c2 c3 : F) : Tensor F (2 + 2) 4 :=
  fun idx =>
    c0 * monomialTensor (F := F) (d := 2 + 2) (exp4 0 1 1 2) idx +
    c1 * monomialTensor (F := F) (d := 2 + 2) (exp4 1 0 1 2) idx +
    c2 * monomialTensor (F := F) (d := 2 + 2) (exp4 1 1 0 2) idx +
    c3 * monomialTensor (F := F) (d := 2 + 2) (exp4 1 1 1 1) idx

theorem contract0_D1112 (f : Fin 4 → F) :
    contract0 f (monomialTensor (F := F) (d := 5) (exp4 1 1 1 2)) =
    slice1112 (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) := by
  funext idx; unfold contract0 slice1112
  rw [finSum_4]
  have h0 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp4 1 1 1 2) (j := ⟨0, by omega⟩) (by simp [exp4]) idx
  have h1 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp4 1 1 1 2) (j := ⟨1, by omega⟩) (by simp [exp4]) idx
  have h2 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp4 1 1 1 2) (j := ⟨2, by omega⟩) (by simp [exp4]) idx
  have h3 := slice0_monomialTensor_pos (F := F) (d := 4) (a := exp4 1 1 1 2) (j := ⟨3, by omega⟩) (by simp [exp4]) idx
  unfold slice0 at h0 h1 h2 h3
  have hd0 : decExp (exp4 1 1 1 2) ⟨0, by omega⟩ = exp4 0 1 1 2 := by
    funext i; unfold decExp exp4; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => simp
  have hd1 : decExp (exp4 1 1 1 2) ⟨1, by omega⟩ = exp4 1 0 1 2 := by
    funext i; unfold decExp exp4; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => simp
  have hd2 : decExp (exp4 1 1 1 2) ⟨2, by omega⟩ = exp4 1 1 0 2 := by
    funext i; unfold decExp exp4; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => simp
  have hd3 : decExp (exp4 1 1 1 2) ⟨3, by omega⟩ = exp4 1 1 1 1 := by
    funext i; unfold decExp exp4; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => simp
  rw [h0, h1, h2, h3, hd0, hd1, hd2, hd3]

/-- Explicit `7 × 7` matrix of `slice1112 c0 c1 c2 c3` on `B7_4 × B7_4`. -/
def mat1112 (c0 c1 c2 c3 : F) (i j : Fin 7) : F :=
  match i.val, j.val with
  | 0, 5 => c3 | 0, 6 => c2
  | 1, 4 => c3 | 1, 6 => c1
  | 2, 3 => c3 | 2, 4 => c2 | 2, 5 => c1
  | 3, 2 => c3 | 3, 6 => c0
  | 4, 1 => c3 | 4, 2 => c2 | 4, 5 => c0
  | 5, 0 => c3 | 5, 2 => c1 | 5, 4 => c0
  | 6, 0 => c2 | 6, 1 => c1 | 6, 3 => c0
  | _, _ => 0

theorem slice1112_B7_eq (c0 c1 c2 c3 : F) (i j : Fin 7) :
    slice1112 c0 c1 c2 c3 (appendFin (B7_4 i) (B7_4 j)) = mat1112 c0 c1 c2 c3 i j := by
  unfold slice1112 mat1112 B7_4
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 =>
    simp only [eval_D4_ite, Nat.reduceAdd, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
               Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero]

private theorem slice1112_k2_base_hyps (c0 c1 c2 c3 : F) (p : Fin 4) (hp : p.val < 3) :
    (∀ β, slice1112 c0 c1 c2 c3 (appendFin (fun _ => p) β) = 0) ∧
    (∀ α, slice1112 c0 c1 c2 c3 (appendFin α (fun _ => p)) = 0) ∧
    (∀ s1 s2 j β, slice1112 c0 c1 c2 c3 (appendFin (oneVar p s1 j) β) =
                  slice1112 c0 c1 c2 c3 (appendFin (oneVar p s2 j) β)) ∧
    (∀ α s1 s2 j, slice1112 c0 c1 c2 c3 (appendFin α (oneVar p s1 j)) =
                  slice1112 c0 c1 c2 c3 (appendFin α (oneVar p s2 j))) := by
  have hp_le : ∀ a0 a1 a2 a3 : Nat, a0 ≤ 1 → a1 ≤ 1 → a2 ≤ 1 → exp4 a0 a1 a2 a3 p ≤ 1 := by
    intro a0 a1 a2 a3 h0 h1 h2
    rcases p with ⟨pv, _⟩; match pv with
    | 0 => simp [exp4]; exact h0
    | 1 => simp [exp4]; exact h1
    | 2 => simp [exp4]; exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β; unfold slice1112
    rw [monomialTensor_k2_const_zero_L _ p (hp_le 0 1 1 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_L _ p (hp_le 1 0 1 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_L _ p (hp_le 1 1 0 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_L _ p (hp_le 1 1 1 1 (by omega) (by omega) (by omega)),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero,
        Field.add_zero, Field.add_zero, Field.add_zero]
  · intro α; unfold slice1112
    rw [monomialTensor_k2_const_zero_R _ p (hp_le 0 1 1 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_R _ p (hp_le 1 0 1 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_R _ p (hp_le 1 1 0 2 (by omega) (by omega) (by omega)),
        monomialTensor_k2_const_zero_R _ p (hp_le 1 1 1 1 (by omega) (by omega) (by omega)),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero,
        Field.add_zero, Field.add_zero, Field.add_zero]
  · intro s1 s2 j β; unfold slice1112
    rw [monomialTensor_appendFin_oneVar_sym_L (exp4 0 1 1 2) p s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp4 1 0 1 2) p s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp4 1 1 0 2) p s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp4 1 1 1 1) p s1 s2 j β]
  · intro α s1 s2 j; unfold slice1112
    rw [monomialTensor_appendFin_oneVar_sym_R (exp4 0 1 1 2) α p s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp4 1 0 1 2) α p s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp4 1 1 0 2) α p s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp4 1 1 1 1) α p s1 s2 j]

/-- **`slice1112_rank_ge_9`:** Over every field with `char ∉ {2, 3}`, `c0*c1*c2*c3 ≠ 0 ⇒ R_F(slice1112) ≥ 9`. -/
theorem slice1112_rank_ge_9 (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {c0 c1 c2 c3 : F} (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice1112 c0 c1 c2 c3) R) : 9 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice1112_k2_base_hyps c0 c1 c2 c3 ⟨0, by omega⟩ (by dsimp; omega)
  have h1 : oneVar (⟨0, by omega⟩ : Fin 4) ⟨1, by omega⟩ ⟨1, by omega⟩ = B7_4 ⟨0, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B7_4, pair2]
  have hLnz : ∃ s j β, slice1112 c0 c1 c2 c3 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
    ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B7_4 ⟨5, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc3⟩
  have hRnz : ∃ α s j, slice1112 c0 c1 c2 c3 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
    ⟨B7_4 ⟨5, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc3⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 7) (by omega) ⟨0, by omega⟩ (slice1112 c0 c1 c2 c3) B7_4 B7_4
    _ hL0 hR0 hLs hRs hLnz hRnz hR
  intro x hx
  have hrow : ∀ i : Fin 7, finSum 7 (fun j => mat1112 c0 c1 c2 c3 i j * x j) = 0 := fun i => by
    have h' := hx i; rw [finSum_congr (fun j => by rw [slice1112_B7_eq])] at h'; exact h'
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩; let x4 := x ⟨4, by omega⟩; let x5 := x ⟨5, by omega⟩; let x6 := x ⟨6, by omega⟩
  have r0 : c3 * x5 + c2 * x6 = 0 := by
    have h' := hrow ⟨0, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.zero_add] at h'; exact h'
  have r1 : c3 * x4 + c1 * x6 = 0 := by
    have h' := hrow ⟨1, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have r2 : c3 * x3 + c2 * x4 + c1 * x5 = 0 := by
    have h' := hrow ⟨2, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have r3 : c3 * x2 + c0 * x6 = 0 := by
    have h' := hrow ⟨3, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have r4 : c3 * x1 + c2 * x2 + c0 * x5 = 0 := by
    have h' := hrow ⟨4, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have r5 : c3 * x0 + c1 * x2 + c0 * x4 = 0 := by
    have h' := hrow ⟨5, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.add_zero] at h'; exact h'
  have r6 : c2 * x0 + c1 * x1 + c0 * x3 = 0 := by
    have h' := hrow ⟨6, by omega⟩; rw [finSum_7] at h'; simp only [mat1112, Field.zero_mul, Field.add_zero] at h'; exact h'
  have e5 : c3 * x5 = -(c2 * x6) := Field.neg_unique (by rw [Field.add_comm]; exact r0)
  have e4 : c3 * x4 = -(c1 * x6) := Field.neg_unique (by rw [Field.add_comm]; exact r1)
  have e2 : c3 * x2 = -(c0 * x6) := Field.neg_unique (by rw [Field.add_comm]; exact r3)
  have e3 : (c3 * c3) * x3 = Field.ofNat 2 * (c1 * c2 * x6) := by
    have h := congrArg (fun z => c3 * z) r2
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c3 * (c2 * x4) = c2 * (c3 * x4) by ac_rfl,
        show c3 * (c1 * x5) = c1 * (c3 * x5) by ac_rfl, e4, e5, Field.mul_neg, Field.mul_neg,
        show c2 * (c1 * x6) = c1 * c2 * x6 by ac_rfl, show c1 * (c2 * x6) = c1 * c2 * x6 by ac_rfl,
        Field.add_assoc, ← Field.neg_add, Field.add_comm] at h
    have hn := Field.neg_unique h
    rw [Field.neg_neg] at hn; rw [Field.two_mul_eq_add]; exact hn
  have e1 : (c3 * c3) * x1 = Field.ofNat 2 * (c0 * c2 * x6) := by
    have h := congrArg (fun z => c3 * z) r4
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c3 * (c2 * x2) = c2 * (c3 * x2) by ac_rfl,
        show c3 * (c0 * x5) = c0 * (c3 * x5) by ac_rfl, e2, e5, Field.mul_neg, Field.mul_neg,
        show c2 * (c0 * x6) = c0 * c2 * x6 by ac_rfl, show c0 * (c2 * x6) = c0 * c2 * x6 by ac_rfl,
        Field.add_assoc, ← Field.neg_add, Field.add_comm] at h
    have hn := Field.neg_unique h
    rw [Field.neg_neg] at hn; rw [Field.two_mul_eq_add]; exact hn
  have e0 : (c3 * c3) * x0 = Field.ofNat 2 * (c0 * c1 * x6) := by
    have h := congrArg (fun z => c3 * z) r5
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c3 * (c1 * x2) = c1 * (c3 * x2) by ac_rfl,
        show c3 * (c0 * x4) = c0 * (c3 * x4) by ac_rfl, e2, e4, Field.mul_neg, Field.mul_neg,
        show c1 * (c0 * x6) = c0 * c1 * x6 by ac_rfl, show c0 * (c1 * x6) = c0 * c1 * x6 by ac_rfl,
        Field.add_assoc, ← Field.neg_add, Field.add_comm] at h
    have hn := Field.neg_unique h
    rw [Field.neg_neg] at hn; rw [Field.two_mul_eq_add]; exact hn
  have e6 : (Field.ofNat 3 * Field.ofNat 2 * c0 * c1 * c2) * x6 = 0 := by
    have h := congrArg (fun z => (c3 * c3) * z) r6
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero,
        show (c3 * c3) * (c2 * x0) = c2 * ((c3 * c3) * x0) by ac_rfl,
        show (c3 * c3) * (c1 * x1) = c1 * ((c3 * c3) * x1) by ac_rfl,
        show (c3 * c3) * (c0 * x3) = c0 * ((c3 * c3) * x3) by ac_rfl, e0, e1, e3] at h
    have ht0 : c2 * (Field.ofNat 2 * (c0 * c1 * x6)) = Field.ofNat 2 * c0 * c1 * c2 * x6 := by ac_rfl
    have ht1 : c1 * (Field.ofNat 2 * (c0 * c2 * x6)) = Field.ofNat 2 * c0 * c1 * c2 * x6 := by ac_rfl
    have ht2 : c0 * (Field.ofNat 2 * (c1 * c2 * x6)) = Field.ofNat 2 * c0 * c1 * c2 * x6 := by ac_rfl
    rw [ht0, ht1, ht2] at h
    have h3s : Field.ofNat (F := F) 3 = (1 + 1) + 1 := by simp [Field.ofNat, Field.zero_add]
    have hsum : (Field.ofNat 3 * Field.ofNat 2 * c0 * c1 * c2) * x6 =
                (Field.ofNat 2 * c0 * c1 * c2 * x6 + Field.ofNat 2 * c0 * c1 * c2 * x6) +
                Field.ofNat 2 * c0 * c1 * c2 * x6 := by
      have ha : (Field.ofNat 3 * Field.ofNat 2 * c0 * c1 * c2) * x6 =
                Field.ofNat 3 * (Field.ofNat 2 * c0 * c1 * c2 * x6) := by ac_rfl
      rw [ha, h3s, Field.right_distrib, Field.right_distrib, Field.one_mul]
    rw [hsum]; exact h
  have hcoef : Field.ofNat (F := F) 3 * Field.ofNat 2 * c0 * c1 * c2 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero h3 h2) hc0) hc1) hc2
  have hc3sq : c3 * c3 ≠ 0 := Field.mul_ne_zero hc3 hc3
  have hx6 : x6 = 0 := by rcases Field.mul_eq_zero e6 with hz | hz; exact absurd hz hcoef; exact hz
  have hx5 : x5 = 0 := by rw [hx6, Field.mul_zero, Field.neg_zero] at e5; rcases Field.mul_eq_zero e5 with hz | hz; exact absurd hz hc3; exact hz
  have hx4 : x4 = 0 := by rw [hx6, Field.mul_zero, Field.neg_zero] at e4; rcases Field.mul_eq_zero e4 with hz | hz; exact absurd hz hc3; exact hz
  have hx2 : x2 = 0 := by rw [hx6, Field.mul_zero, Field.neg_zero] at e2; rcases Field.mul_eq_zero e2 with hz | hz; exact absurd hz hc3; exact hz
  have hx3 : x3 = 0 := by rw [hx6, Field.mul_zero, Field.mul_zero] at e3; rcases Field.mul_eq_zero e3 with hz | hz; exact absurd hz hc3sq; exact hz
  have hx1 : x1 = 0 := by rw [hx6, Field.mul_zero, Field.mul_zero] at e1; rcases Field.mul_eq_zero e1 with hz | hz; exact absurd hz hc3sq; exact hz
  have hx0 : x0 = 0 := by rw [hx6, Field.mul_zero, Field.mul_zero] at e0; rcases Field.mul_eq_zero e0 with hz | hz; exact absurd hz hc3sq; exact hz
  intro j; rcases j with ⟨jv, hj⟩
  match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3 | 4 => exact hx4 | 5 => exact hx5 | 6 => exact hx6

/-- **`slice1112_rank_ge_8`:** Over EVERY field `F`, `c3 ≠ 0 ⇒ R_F(slice1112 c0 c1 c2 c3) ≥ 8`. -/
theorem slice1112_rank_ge_8 {c0 c1 c2 c3 : F} (hc3 : c3 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice1112 c0 c1 c2 c3) R) : 8 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice1112_k2_base_hyps c0 c1 c2 c3 ⟨0, by omega⟩ (by dsimp; omega)
  have h1 : oneVar (⟨0, by omega⟩ : Fin 4) ⟨1, by omega⟩ ⟨1, by omega⟩ = B7_4 ⟨0, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B7_4, pair2]
  have hLnz : ∃ s j β, slice1112 c0 c1 c2 c3 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
    ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B7_4 ⟨5, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc3⟩
  have hRnz : ∃ α s j, slice1112 c0 c1 c2 c3 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
    ⟨B7_4 ⟨5, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc3⟩
  let sub : Fin 6 → Fin 7 := fun i => ⟨i.val, by have := i.isLt; omega⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 6) (by omega) ⟨0, by omega⟩ (slice1112 c0 c1 c2 c3)
    (fun i => B7_4 (sub i)) (fun i => B7_4 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
  intro x hx
  have hrow : ∀ i : Fin 6, finSum 6 (fun j => mat1112 c0 c1 c2 c3 (sub i) (sub j) * x j) = 0 := fun i => by
    have h' := hx i; rw [finSum_congr (fun j => by rw [slice1112_B7_eq])] at h'; exact h'
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩; let x4 := x ⟨4, by omega⟩; let x5 := x ⟨5, by omega⟩
  have r0 : c3 * x5 = 0 := by
    have h' := hrow ⟨0, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx5 : x5 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc3; exact hz
  have r1 : c3 * x4 = 0 := by
    have h' := hrow ⟨1, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have hx4 : x4 = 0 := by rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc3; exact hz
  have r3 : c3 * x2 = 0 := by
    have h' := hrow ⟨3, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have hx2 : x2 = 0 := by rcases Field.mul_eq_zero r3 with hz | hz; exact absurd hz hc3; exact hz
  have r2 : c3 * x3 + c2 * x4 + c1 * x5 = 0 := by
    have h' := hrow ⟨2, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx3 : x3 = 0 := by
    rw [hx4, hx5, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r2
    rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc3; exact hz
  have r4 : c3 * x1 + c2 * x2 + c0 * x5 = 0 := by
    have h' := hrow ⟨4, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have hx1 : x1 = 0 := by
    rw [hx2, hx5, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r4
    rcases Field.mul_eq_zero r4 with hz | hz; exact absurd hz hc3; exact hz
  have r5 : c3 * x0 + c1 * x2 + c0 * x4 = 0 := by
    have h' := hrow ⟨5, by omega⟩; rw [finSum_6] at h'; simp only [sub, mat1112, Field.zero_mul, Field.add_zero] at h'; exact h'
  have hx0 : x0 = 0 := by
    rw [hx2, hx4, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r5
    rcases Field.mul_eq_zero r5 with hz | hz; exact absurd hz hc3; exact hz
  intro j; rcases j with ⟨jv, hj⟩
  match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3 | 4 => exact hx4 | 5 => exact hx5

/-- **`slice1112_rank_ge_6`:** Over EVERY field `F`, `(c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ⇒ R_F(slice1112 c0 c1 c2 0) ≥ 6`. -/
theorem slice1112_rank_ge_6 {c0 c1 c2 : F} (h : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice1112 c0 c1 c2 0) R) : 6 ≤ R := by
  rcases h with hc0 | hc1 | hc2
  · obtain ⟨hL0, hR0, hLs, hRs⟩ := slice1112_k2_base_hyps c0 c1 c2 0 ⟨1, by omega⟩ (by dsimp; omega)
    let sub : Fin 4 → Fin 7 := fun i => ⟨i.val + 3, by have := i.isLt; omega⟩
    have h1 : oneVar (⟨1, by omega⟩ : Fin 4) ⟨1, by omega⟩ ⟨2, by omega⟩ = B7_4 ⟨3, by omega⟩ := by
      funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B7_4, pair2]
    have hLnz : ∃ s j β, slice1112 c0 c1 c2 0 (appendFin (oneVar ⟨1, by omega⟩ s j) β) ≠ 0 :=
      ⟨⟨1, by omega⟩, ⟨2, by omega⟩, B7_4 ⟨6, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc0⟩
    have hRnz : ∃ α s j, slice1112 c0 c1 c2 0 (appendFin α (oneVar ⟨1, by omega⟩ s j)) ≠ 0 :=
      ⟨B7_4 ⟨6, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc0⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨1, by omega⟩ (slice1112 c0 c1 c2 0)
      (fun i => B7_4 (sub i)) (fun i => B7_4 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    apply antidiag_mat_inj _ c0 hc0
    intro i j; rw [slice1112_B7_eq]; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp [sub, mat1112]
  · obtain ⟨hL0, hR0, hLs, hRs⟩ := slice1112_k2_base_hyps c0 c1 c2 0 ⟨2, by omega⟩ (by dsimp; omega)
    let sub : Fin 4 → Fin 7 := fun i =>
      match i.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨5, by omega⟩ | _ => ⟨6, by omega⟩
    have h1 : oneVar (⟨2, by omega⟩ : Fin 4) ⟨0, by omega⟩ ⟨0, by omega⟩ = B7_4 ⟨1, by omega⟩ := by
      funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B7_4, pair2]
    have hLnz : ∃ s j β, slice1112 c0 c1 c2 0 (appendFin (oneVar ⟨2, by omega⟩ s j) β) ≠ 0 :=
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, B7_4 ⟨6, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc1⟩
    have hRnz : ∃ α s j, slice1112 c0 c1 c2 0 (appendFin α (oneVar ⟨2, by omega⟩ s j)) ≠ 0 :=
      ⟨B7_4 ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc1⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨2, by omega⟩ (slice1112 c0 c1 c2 0)
      (fun i => B7_4 (sub i)) (fun i => B7_4 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    apply antidiag_mat_inj _ c1 hc1
    intro i j; rw [slice1112_B7_eq]; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  · obtain ⟨hL0, hR0, hLs, hRs⟩ := slice1112_k2_base_hyps c0 c1 c2 0 ⟨0, by omega⟩ (by dsimp; omega)
    let sub : Fin 4 → Fin 7 := fun i =>
      match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨4, by omega⟩ | _ => ⟨6, by omega⟩
    have h1 : oneVar (⟨0, by omega⟩ : Fin 4) ⟨1, by omega⟩ ⟨1, by omega⟩ = B7_4 ⟨0, by omega⟩ := by
      funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B7_4, pair2]
    have hLnz : ∃ s j β, slice1112 c0 c1 c2 0 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
      ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B7_4 ⟨6, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc2⟩
    have hRnz : ∃ α s j, slice1112 c0 c1 c2 0 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
      ⟨B7_4 ⟨6, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice1112_B7_eq]; exact hc2⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨0, by omega⟩ (slice1112 c0 c1 c2 0)
      (fun i => B7_4 (sub i)) (fun i => B7_4 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    apply antidiag_mat_inj _ c2 hc2
    intro i j; rw [slice1112_B7_eq]; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

end Slice1112

/-! ## 3. `D_{1, 2, 3}` Mode-(0,1) Slice Ranks (`slice123` & Cubic `Q123`) -/

section Slice123

variable {F : Type} [Field F]

/-- The exact cubic invariant `Q123(c1, c2, c3, c4, c5) = 3 c2 c4² - 2 c5 (c2 c3 + c1 c4)`
appearing in `det(M_5(c)) = c5² * Q123(c)`. -/
def Q123 (c1 c2 c3 c4 c5 : F) : F :=
  Field.ofNat 3 * c2 * c4 * c4 - Field.ofNat 2 * c5 * (c2 * c3 + c1 * c4)

noncomputable def slice123 (c1 c2 c3 c4 c5 : F) : Tensor F (2 + 2) 3 :=
  fun idx =>
    c1 * monomialTensor (F := F) (d := 2 + 2) (exp3 0 1 3) idx +
    c2 * monomialTensor (F := F) (d := 2 + 2) (exp3 0 2 2) idx +
    c3 * monomialTensor (F := F) (d := 2 + 2) (exp3 1 0 3) idx +
    c4 * monomialTensor (F := F) (d := 2 + 2) (exp3 1 1 2) idx +
    c5 * monomialTensor (F := F) (d := 2 + 2) (exp3 1 2 1) idx

/-- Exact evaluation of `contract01 g D_{1,2,3}` for ANY bilinear form `g : Fin 3 → Fin 3 → F`! -/
theorem contract01_D123 (g : Fin 3 → Fin 3 → F) :
    contract01 g (monomialTensor (F := F) (d := 6) (exp3 1 2 3)) =
    slice123
      (g ⟨0, by omega⟩ ⟨1, by omega⟩ + g ⟨1, by omega⟩ ⟨0, by omega⟩)
      (g ⟨0, by omega⟩ ⟨2, by omega⟩ + g ⟨2, by omega⟩ ⟨0, by omega⟩)
      (g ⟨1, by omega⟩ ⟨1, by omega⟩)
      (g ⟨1, by omega⟩ ⟨2, by omega⟩ + g ⟨2, by omega⟩ ⟨1, by omega⟩)
      (g ⟨2, by omega⟩ ⟨2, by omega⟩) := by
  funext idx; unfold contract01 slice123
  have hstep : ∀ (i j : Fin 3),
      monomialTensor (F := F) (d := 6) (exp3 1 2 3) (consFin i (consFin j idx)) =
      match i.val, j.val with
      | 0, 0 => 0
      | 0, 1 | 1, 0 => monomialTensor (F := F) (d := 4) (exp3 0 1 3) idx
      | 0, 2 | 2, 0 => monomialTensor (F := F) (d := 4) (exp3 0 2 2) idx
      | 1, 1 => monomialTensor (F := F) (d := 4) (exp3 1 0 3) idx
      | 1, 2 | 2, 1 => monomialTensor (F := F) (d := 4) (exp3 1 1 2) idx
      | _, _ => monomialTensor (F := F) (d := 4) (exp3 1 2 1) idx := by
    intro i j
    have h1 := slice0_monomialTensor_pos (F := F) (d := 5) (a := exp3 1 2 3) (j := i)
      (by rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp [exp3]) (consFin j idx)
    unfold slice0 at h1; rw [h1]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 =>
      have hd : decExp (exp3 1 2 3) ⟨0, hi⟩ = exp3 0 2 3 := by
        funext t; unfold decExp exp3; rcases t with ⟨tv, _⟩; match tv with | 0 | 1 | 2 => simp
      rw [hd]
      exact slice0_monomialTensor_zero (F := F) (d := 4) (a := exp3 0 2 3) (j := ⟨0, hj⟩) (by simp [exp3]) idx
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 =>
      have h2 := slice0_monomialTensor_pos (F := F) (d := 4)
        (a := decExp (exp3 1 2 3) ⟨_, hi⟩) (j := ⟨_, hj⟩)
        (by unfold decExp exp3; simp) idx
      unfold slice0 at h2; rw [h2]
      congr 1; funext t; unfold decExp exp3; rcases t with ⟨tv, _⟩; match tv with | 0 | 1 | 2 => simp
  rw [finSum_3, finSum_3, finSum_3, finSum_3]
  rw [hstep ⟨0, by omega⟩ ⟨0, by omega⟩, hstep ⟨0, by omega⟩ ⟨1, by omega⟩, hstep ⟨0, by omega⟩ ⟨2, by omega⟩,
      hstep ⟨1, by omega⟩ ⟨0, by omega⟩, hstep ⟨1, by omega⟩ ⟨1, by omega⟩, hstep ⟨1, by omega⟩ ⟨2, by omega⟩,
      hstep ⟨2, by omega⟩ ⟨0, by omega⟩, hstep ⟨2, by omega⟩ ⟨1, by omega⟩, hstep ⟨2, by omega⟩ ⟨2, by omega⟩]
  simp only [Field.mul_zero, Field.zero_add]
  rw [Field.right_distrib, Field.right_distrib, Field.right_distrib]
  ac_rfl

/-- Explicit `5 × 5` matrix of `slice123 c1 c2 c3 c4 c5` on `B5_3 × B5_3`. -/
def mat123 (c1 c2 c3 c4 c5 : F) (i j : Fin 5) : F :=
  match i.val, j.val with
  | 0, 3 => c5 | 0, 4 => c4
  | 1, 2 => c5 | 1, 3 => c4 | 1, 4 => c3
  | 2, 1 => c5 | 2, 4 => c2
  | 3, 0 => c5 | 3, 1 => c4 | 3, 3 => c2 | 3, 4 => c1
  | 4, 0 => c4 | 4, 1 => c3 | 4, 2 => c2 | 4, 3 => c1
  | _, _ => 0

theorem slice123_B5_eq (c1 c2 c3 c4 c5 : F) (i j : Fin 5) :
    slice123 c1 c2 c3 c4 c5 (appendFin (B5_3 i) (B5_3 j)) = mat123 c1 c2 c3 c4 c5 i j := by
  unfold slice123 mat123 B5_3
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
    simp only [eval_D3_ite, Nat.reduceAdd, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
               Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero]

private theorem slice123_k2_p0_hyps (c1 c2 c3 c4 c5 : F) :
    (∀ β, slice123 c1 c2 c3 c4 c5 (appendFin (fun _ => ⟨0, by omega⟩) β) = 0) ∧
    (∀ α, slice123 c1 c2 c3 c4 c5 (appendFin α (fun _ => ⟨0, by omega⟩)) = 0) ∧
    (∀ s1 s2 j β, slice123 c1 c2 c3 c4 c5 (appendFin (oneVar ⟨0, by omega⟩ s1 j) β) =
                  slice123 c1 c2 c3 c4 c5 (appendFin (oneVar ⟨0, by omega⟩ s2 j) β)) ∧
    (∀ α s1 s2 j, slice123 c1 c2 c3 c4 c5 (appendFin α (oneVar ⟨0, by omega⟩ s1 j)) =
                  slice123 c1 c2 c3 c4 c5 (appendFin α (oneVar ⟨0, by omega⟩ s2 j))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β; unfold slice123
    rw [monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_L _ ⟨0, by omega⟩ (by simp [exp3]),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero,
        Field.add_zero, Field.add_zero, Field.add_zero, Field.add_zero]
  · intro α; unfold slice123
    rw [monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        monomialTensor_k2_const_zero_R _ ⟨0, by omega⟩ (by simp [exp3]),
        Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero, Field.mul_zero,
        Field.add_zero, Field.add_zero, Field.add_zero, Field.add_zero]
  · intro s1 s2 j β; unfold slice123
    rw [monomialTensor_appendFin_oneVar_sym_L (exp3 0 1 3) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 0 2 2) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 1 0 3) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 1 1 2) ⟨0, by omega⟩ s1 s2 j β,
        monomialTensor_appendFin_oneVar_sym_L (exp3 1 2 1) ⟨0, by omega⟩ s1 s2 j β]
  · intro α s1 s2 j; unfold slice123
    rw [monomialTensor_appendFin_oneVar_sym_R (exp3 0 1 3) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 0 2 2) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 1 0 3) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 1 1 2) α ⟨0, by omega⟩ s1 s2 j,
        monomialTensor_appendFin_oneVar_sym_R (exp3 1 2 1) α ⟨0, by omega⟩ s1 s2 j]

/-- **`slice123_rank_ge_7`:** Over EVERY field `F`, `c5 ≠ 0 ∧ Q123 c1 c2 c3 c4 c5 ≠ 0 ⇒ R_F(slice123) ≥ 7`. -/
theorem slice123_rank_ge_7 {c1 c2 c3 c4 c5 : F} (hc5 : c5 ≠ 0) (hQ : Q123 c1 c2 c3 c4 c5 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 c2 c3 c4 c5) R) : 7 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice123_k2_p0_hyps c1 c2 c3 c4 c5
  have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
  have hLnz : ∃ s j β, slice123 c1 c2 c3 c4 c5 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
    ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B5_3 ⟨3, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc5⟩
  have hRnz : ∃ α s j, slice123 c1 c2 c3 c4 c5 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
    ⟨B5_3 ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc5⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 5) (by omega) ⟨0, by omega⟩ (slice123 c1 c2 c3 c4 c5) B5_3 B5_3
    _ hL0 hR0 hLs hRs hLnz hRnz hR
  intro x hx
  have hrow : ∀ i : Fin 5, finSum 5 (fun j => mat123 c1 c2 c3 c4 c5 i j * x j) = 0 := fun i => by
    have h' := hx i; rw [finSum_congr (fun j => by rw [slice123_B5_eq])] at h'; exact h'
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩; let x4 := x ⟨4, by omega⟩
  have r0 : c5 * x3 + c4 * x4 = 0 := by
    have h' := hrow ⟨0, by omega⟩; rw [finSum_5] at h'; simp only [mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have r1 : c5 * x2 + c4 * x3 + c3 * x4 = 0 := by
    have h' := hrow ⟨1, by omega⟩; rw [finSum_5] at h'; simp only [mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have r2 : c5 * x1 + c2 * x4 = 0 := by
    have h' := hrow ⟨2, by omega⟩; rw [finSum_5] at h'; simp only [mat123, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
  have r3 : c5 * x0 + c4 * x1 + c2 * x3 + c1 * x4 = 0 := by
    have h' := hrow ⟨3, by omega⟩; rw [finSum_5] at h'; simp only [mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
  have r4 : c4 * x0 + c3 * x1 + c2 * x2 + c1 * x3 = 0 := by
    have h' := hrow ⟨4, by omega⟩; rw [finSum_5] at h'; simp only [mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
  have e3 : c5 * x3 = -(c4 * x4) := Field.neg_unique (by rw [Field.add_comm]; exact r0)
  have e1 : c5 * x1 = -(c2 * x4) := Field.neg_unique (by rw [Field.add_comm]; exact r2)
  have e2 : (c5 * c5) * x2 = (c4 * c4 - c3 * c5) * x4 := by
    have h := congrArg (fun z => c5 * z) r1
    rw [Field.left_distrib, Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c5 * (c4 * x3) = c4 * (c5 * x3) by ac_rfl, e3, Field.mul_neg,
        Field.add_assoc, Field.add_comm ((c5 * c5) * x2)] at h
    have hn := Field.neg_unique h
    rw [Field.neg_add, Field.neg_neg] at hn
    rw [hn, Field.sub_mul, Field.sub_eq_add_neg]; congr 1 <;> ac_rfl
  have e0 : (c5 * c5) * x0 = (Field.ofNat 2 * c2 * c4 - c1 * c5) * x4 := by
    have h := congrArg (fun z => c5 * z) r3
    rw [Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.mul_zero, ← Field.mul_assoc,
        show c5 * (c4 * x1) = c4 * (c5 * x1) by ac_rfl,
        show c5 * (c2 * x3) = c2 * (c5 * x3) by ac_rfl, e1, e3, Field.mul_neg, Field.mul_neg] at h
    have hgrp : (-(c4 * (c2 * x4)) + -(c2 * (c4 * x4)) + c5 * (c1 * x4)) + (c5 * c5) * x0 = 0 := by
      rw [← h]; ac_rfl
    have hn := Field.neg_unique hgrp
    rw [hn, Field.neg_add, Field.neg_add, Field.neg_neg, Field.neg_neg, Field.sub_mul,
        Field.sub_eq_add_neg]
    have h2 : Field.ofNat 2 * c2 * c4 * x4 = c4 * (c2 * x4) + c2 * (c4 * x4) := by
      have ha : Field.ofNat 2 * c2 * c4 * x4 = Field.ofNat 2 * (c2 * c4 * x4) := by ac_rfl
      rw [ha, Field.two_mul_eq_add]; congr 1 <;> ac_rfl
    rw [h2]; congr 1; ac_rfl
  have e4 : Q123 c1 c2 c3 c4 c5 * x4 = 0 := by
    have h := congrArg (fun z => (c5 * c5) * z) r4
    rw [Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.mul_zero,
        show (c5 * c5) * (c4 * x0) = c4 * ((c5 * c5) * x0) by ac_rfl,
        show (c5 * c5) * (c3 * x1) = (c3 * c5) * (c5 * x1) by ac_rfl,
        show (c5 * c5) * (c2 * x2) = c2 * ((c5 * c5) * x2) by ac_rfl,
        show (c5 * c5) * (c1 * x3) = (c1 * c5) * (c5 * x3) by ac_rfl,
        e0, e1, e2, e3, Field.mul_neg, Field.mul_neg, Field.sub_mul, Field.sub_mul,
        Field.mul_sub, Field.mul_sub] at h
    have hQeq : Q123 c1 c2 c3 c4 c5 * x4 =
                c4 * (Field.ofNat 2 * c2 * c4 * x4) - c4 * (c1 * c5 * x4) +
                -(c3 * c5 * (c2 * x4)) +
                (c2 * (c4 * c4 * x4) - c2 * (c3 * c5 * x4)) +
                -(c1 * c5 * (c4 * x4)) := by
      unfold Q123
      rw [Field.sub_mul, Field.left_distrib, Field.right_distrib, Field.sub_eq_add_neg,
          Field.neg_add, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
      have h3s : Field.ofNat (F := F) 3 * c2 * c4 * c4 * x4 =
                 c4 * (Field.ofNat 2 * c2 * c4 * x4) + c2 * (c4 * c4 * x4) := by
        have h3eq : Field.ofNat (F := F) 3 = Field.ofNat 2 + 1 := rfl
        have ha : Field.ofNat 3 * c2 * c4 * c4 * x4 = Field.ofNat 3 * (c2 * c4 * c4 * x4) := by ac_rfl
        rw [ha, h3eq, Field.right_distrib, Field.one_mul]; congr 1 <;> ac_rfl
      have h2a : Field.ofNat 2 * c5 * (c2 * c3) * x4 = c3 * c5 * (c2 * x4) + c2 * (c3 * c5 * x4) := by
        have ha : Field.ofNat 2 * c5 * (c2 * c3) * x4 = Field.ofNat 2 * (c2 * c3 * c5 * x4) := by ac_rfl
        rw [ha, Field.two_mul_eq_add]; congr 1 <;> ac_rfl
      have h2b : Field.ofNat 2 * c5 * (c1 * c4) * x4 = c4 * (c1 * c5 * x4) + c1 * c5 * (c4 * x4) := by
        have ha : Field.ofNat 2 * c5 * (c1 * c4) * x4 = Field.ofNat 2 * (c1 * c4 * c5 * x4) := by ac_rfl
        rw [ha, Field.two_mul_eq_add]; congr 1 <;> ac_rfl
      rw [h3s, h2a, h2b, Field.neg_add, Field.neg_add]; ac_rfl
    rw [hQeq]; exact h
  have hc5sq : c5 * c5 ≠ 0 := Field.mul_ne_zero hc5 hc5
  have hx4 : x4 = 0 := by rcases Field.mul_eq_zero e4 with hz | hz; exact absurd hz hQ; exact hz
  have hx3 : x3 = 0 := by rw [hx4, Field.mul_zero, Field.neg_zero] at e3; rcases Field.mul_eq_zero e3 with hz | hz; exact absurd hz hc5; exact hz
  have hx1 : x1 = 0 := by rw [hx4, Field.mul_zero, Field.neg_zero] at e1; rcases Field.mul_eq_zero e1 with hz | hz; exact absurd hz hc5; exact hz
  have hx2 : x2 = 0 := by rw [hx4, Field.mul_zero] at e2; rcases Field.mul_eq_zero e2 with hz | hz; exact absurd hz hc5sq; exact hz
  have hx0 : x0 = 0 := by rw [hx4, Field.mul_zero] at e0; rcases Field.mul_eq_zero e0 with hz | hz; exact absurd hz hc5sq; exact hz
  intro j; rcases j with ⟨jv, hj⟩
  match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3 | 4 => exact hx4

/-- **`slice123_rank_ge_6`:** Over EVERY field `F`, `(c4 ≠ 0 ∨ c5 ≠ 0) ⇒ R_F(slice123) ≥ 6`. -/
theorem slice123_rank_ge_6 {c1 c2 c3 c4 c5 : F} (h : c4 ≠ 0 ∨ c5 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 c2 c3 c4 c5) R) : 6 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice123_k2_p0_hyps c1 c2 c3 c4 c5
  have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨1, by omega⟩ = B5_3 ⟨0, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
  by_cases hc5 : c5 ≠ 0
  · have hLnz : ∃ s j β, slice123 c1 c2 c3 c4 c5 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
      ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B5_3 ⟨3, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc5⟩
    have hRnz : ∃ α s j, slice123 c1 c2 c3 c4 c5 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
      ⟨B5_3 ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc5⟩
    let sub : Fin 4 → Fin 5 := fun i => ⟨i.val, by have := i.isLt; omega⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨0, by omega⟩ (slice123 c1 c2 c3 c4 c5)
      (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    intro x hx
    have hrow : ∀ i : Fin 4, finSum 4 (fun j => mat123 c1 c2 c3 c4 c5 (sub i) (sub j) * x j) = 0 := fun i => by
      have h' := hx i; rw [finSum_congr (fun j => by rw [slice123_B5_eq])] at h'; exact h'
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩; let x3 := x ⟨3, by omega⟩
    have r0 : c5 * x3 = 0 := by have h' := hrow ⟨0, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx3 : x3 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc5; exact hz
    have r1 : c5 * x2 + c4 * x3 = 0 := by have h' := hrow ⟨1, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx2 : x2 = 0 := by rw [hx3, Field.mul_zero, Field.add_zero] at r1; rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc5; exact hz
    have r2 : c5 * x1 = 0 := by have h' := hrow ⟨2, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add, Field.add_zero] at h'; exact h'
    have hx1 : x1 = 0 := by rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc5; exact hz
    have r3 : c5 * x0 + c4 * x1 + c2 * x3 = 0 := by have h' := hrow ⟨3, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
    have hx0 : x0 = 0 := by rw [hx1, hx3, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r3; rcases Field.mul_eq_zero r3 with hz | hz; exact absurd hz hc5; exact hz
    intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3
  · have hc50 : c5 = 0 := Classical.byContradiction hc5
    have hc4 : c4 ≠ 0 := by rcases h with h4 | h5; exact h4; exact absurd h5 hc5
    have hLnz : ∃ s j β, slice123 c1 c2 c3 c4 c5 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
      ⟨⟨1, by omega⟩, ⟨1, by omega⟩, B5_3 ⟨4, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc4⟩
    have hRnz : ∃ α s j, slice123 c1 c2 c3 c4 c5 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
      ⟨B5_3 ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc4⟩
    let sub : Fin 4 → Fin 5 := fun i =>
      match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨3, by omega⟩ | _ => ⟨4, by omega⟩
    apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) ⟨0, by omega⟩ (slice123 c1 c2 c3 c4 c5)
      (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
    intro x hx
    have hrow : ∀ i : Fin 4, finSum 4 (fun j => mat123 c1 c2 c3 c4 c5 (sub i) (sub j) * x j) = 0 := fun i => by
      have h' := hx i; rw [finSum_congr (fun j => by rw [slice123_B5_eq])] at h'; exact h'
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩; let x3 := x ⟨3, by omega⟩
    have r0 : c4 * x3 = 0 := by have h' := hrow ⟨0, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, hc50, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx3 : x3 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc4; exact hz
    have r1 : c4 * x2 + c3 * x3 = 0 := by have h' := hrow ⟨1, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx2 : x2 = 0 := by rw [hx3, Field.mul_zero, Field.add_zero] at r1; rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc4; exact hz
    have r2 : c4 * x1 + c2 * x2 + c1 * x3 = 0 := by have h' := hrow ⟨2, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, hc50, Field.zero_mul, Field.zero_add] at h'; exact h'
    have hx1 : x1 = 0 := by rw [hx2, hx3, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r2; rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc4; exact hz
    have r3 : c4 * x0 + c3 * x1 + c1 * x2 = 0 := by have h' := hrow ⟨3, by omega⟩; rw [finSum_4] at h'; simp only [sub, mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
    have hx0 : x0 = 0 := by rw [hx1, hx2, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero] at r3; rcases Field.mul_eq_zero r3 with hz | hz; exact absurd hz hc4; exact hz
    intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2 | 3 => exact hx3

/-- **`slice123_rank_ge_5`:** Over EVERY field `F`, `c2 ≠ 0 ∧ c3 ≠ 0 ⇒ R_F(slice123 c1 c2 c3 0 0) ≥ 5`. -/
theorem slice123_rank_ge_5 {c1 c2 c3 : F} (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 c2 c3 0 0) R) : 5 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice123_k2_p0_hyps c1 c2 c3 0 0
  have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨2, by omega⟩ = B5_3 ⟨1, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
  have hLnz : ∃ s j β, slice123 c1 c2 c3 0 0 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
    ⟨⟨1, by omega⟩, ⟨2, by omega⟩, B5_3 ⟨4, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc3⟩
  have hRnz : ∃ α s j, slice123 c1 c2 c3 0 0 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
    ⟨B5_3 ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc3⟩
  let sub : Fin 3 → Fin 5 := fun i =>
    match i.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨3, by omega⟩ | _ => ⟨4, by omega⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 3) (by omega) ⟨0, by omega⟩ (slice123 c1 c2 c3 0 0)
    (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
  intro x hx
  have hrow : ∀ i : Fin 3, finSum 3 (fun j => mat123 c1 c2 c3 0 0 (sub i) (sub j) * x j) = 0 := fun i => by
    have h' := hx i; rw [finSum_congr (fun j => by rw [slice123_B5_eq])] at h'; exact h'
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  have r0 : c3 * x2 = 0 := by have h' := hrow ⟨0, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx2 : x2 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc3; exact hz
  have r1 : c2 * x1 + c1 * x2 = 0 := by have h' := hrow ⟨1, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx1 : x1 = 0 := by rw [hx2, Field.mul_zero, Field.add_zero] at r1; rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc2; exact hz
  have r2 : c3 * x0 + c1 * x1 = 0 := by have h' := hrow ⟨2, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
  have hx0 : x0 = 0 := by rw [hx1, Field.mul_zero, Field.add_zero] at r2; rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc3; exact hz
  intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2

/-- **`slice123_rank_ge_4_c3`:** Over EVERY field `F`, `c3 ≠ 0 ⇒ R_F(slice123 c1 c2 c3 0 0) ≥ 4`. -/
theorem slice123_rank_ge_4_c3 {c1 c2 c3 : F} (hc3 : c3 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 c2 c3 0 0) R) : 4 ≤ R := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := slice123_k2_p0_hyps c1 c2 c3 0 0
  have h1 : oneVar (⟨0, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨2, by omega⟩ = B5_3 ⟨1, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
  have hLnz : ∃ s j β, slice123 c1 c2 c3 0 0 (appendFin (oneVar ⟨0, by omega⟩ s j) β) ≠ 0 :=
    ⟨⟨1, by omega⟩, ⟨2, by omega⟩, B5_3 ⟨4, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc3⟩
  have hRnz : ∃ α s j, slice123 c1 c2 c3 0 0 (appendFin α (oneVar ⟨0, by omega⟩ s j)) ≠ 0 :=
    ⟨B5_3 ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by rw [h1, slice123_B5_eq]; exact hc3⟩
  let sub : Fin 2 → Fin 5 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨4, by omega⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 2) (by omega) ⟨0, by omega⟩ (slice123 c1 c2 c3 0 0)
    (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ hL0 hR0 hLs hRs hLnz hRnz hR
  apply antidiag_mat_inj _ c3 hc3
  intro i j; rw [slice123_B5_eq]; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

/-- **`slice123_rank_ge_4_c1`:** Over EVERY field `F`, `c1 ≠ 0 ⇒ R_F(slice123 c1 0 0 0 0) ≥ 4`. -/
theorem slice123_rank_ge_4_c1 {c1 : F} (hc1 : c1 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 0 0 0 0) R) : 4 ≤ R := by
  have heq : slice123 c1 0 0 0 0 = fun idx => c1 * monomialTensor (F := F) (d := 2 + 2) (exp3 0 1 3) idx := by
    funext idx; unfold slice123
    rw [Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero]
  rw [heq] at hR
  have h1 : oneVar (⟨1, by omega⟩ : Fin 3) ⟨1, by omega⟩ ⟨2, by omega⟩ = B5_3 ⟨3, by omega⟩ := by
    funext s; rcases s with ⟨sv, hs⟩; match sv with | 0 | 1 => simp [oneVar, B5_3, pair2]
  let sub : Fin 2 → Fin 5 := fun i => if i.val = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩
  apply even_flattening_plus_two (F := F) (k := 2) (m := 2) (by omega) ⟨1, by omega⟩
    (fun idx => c1 * monomialTensor (F := F) (d := 2 + 2) (exp3 0 1 3) idx)
    (fun i => B5_3 (sub i)) (fun i => B5_3 (sub i)) _ _ _ _ _ _ _ hR
  · apply antidiag_mat_inj _ c1 hc1
    intro i j
    have hback := slice123_B5_eq (F := F) c1 0 0 0 0 (sub i) (sub j)
    rw [heq] at hback; dsimp only at hback; rw [hback]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
  · intro β; rw [monomialTensor_k2_const_zero_L _ ⟨1, by omega⟩ (by simp [exp3]), Field.mul_zero]
  · intro α; rw [monomialTensor_k2_const_zero_R _ ⟨1, by omega⟩ (by simp [exp3]), Field.mul_zero]
  · intro s1 s2 j β; rw [monomialTensor_appendFin_oneVar_sym_L (exp3 0 1 3) ⟨1, by omega⟩ s1 s2 j β]
  · intro α s1 s2 j; rw [monomialTensor_appendFin_oneVar_sym_R (exp3 0 1 3) α ⟨1, by omega⟩ s1 s2 j]
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, B5_3 ⟨4, by omega⟩, ?_⟩
    have hback := slice123_B5_eq (F := F) c1 0 0 0 0 ⟨3, by omega⟩ ⟨4, by omega⟩
    rw [heq] at hback; dsimp only at hback; rw [h1, hback]; exact hc1
  · refine ⟨B5_3 ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_⟩
    have hback := slice123_B5_eq (F := F) c1 0 0 0 0 ⟨4, by omega⟩ ⟨3, by omega⟩
    rw [heq] at hback; dsimp only at hback; rw [h1, hback]; exact hc1

/-- **`slice123_rank_ge_3_c2`:** Over EVERY field `F`, `c2 ≠ 0 ⇒ R_F(slice123 c1 c2 0 0 0) ≥ 3`. -/
theorem slice123_rank_ge_3_c2 {c1 c2 : F} (hc2 : c2 ≠ 0) {R : Nat}
    (hR : HasTensorRank (slice123 c1 c2 0 0 0) R) : 3 ≤ R := by
  obtain ⟨v, hT⟩ := hR
  let sub : Fin 3 → Fin 5 := fun i => ⟨i.val + 2, by have := i.isLt; omega⟩
  let M : Fin 3 → Fin 3 → F := fun i j => slice123 c1 c2 0 0 0 (appendFin (B5_3 (sub i)) (B5_3 (sub j)))
  apply mat_factor_rank_lb M
    (fun i r => pureTensor (fun s : Fin 2 => v r ⟨s.val, by have := s.isLt; omega⟩) (B5_3 (sub i)))
    (fun r j => pureTensor (fun s : Fin 2 => v r ⟨2 + s.val, by have := s.isLt; omega⟩) (B5_3 (sub j)))
    (fun i j => by
      dsimp only [M]; rw [hT]; apply finSum_congr; intro r; exact pureTensor_appendFin (v r) _ _)
  intro x hx
  have hrow : ∀ i : Fin 3, finSum 3 (fun j => mat123 c1 c2 0 0 0 (sub i) (sub j) * x j) = 0 := fun i => by
    have h' := hx i; dsimp only [M] at h'; rw [finSum_congr (fun j => by rw [slice123_B5_eq])] at h'; exact h'
  let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
  have r0 : c2 * x2 = 0 := by have h' := hrow ⟨0, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx2 : x2 = 0 := by rcases Field.mul_eq_zero r0 with hz | hz; exact absurd hz hc2; exact hz
  have r1 : c2 * x1 + c1 * x2 = 0 := by have h' := hrow ⟨1, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.zero_add] at h'; exact h'
  have hx1 : x1 = 0 := by rw [hx2, Field.mul_zero, Field.add_zero] at r1; rcases Field.mul_eq_zero r1 with hz | hz; exact absurd hz hc2; exact hz
  have r2 : c2 * x0 + c1 * x1 = 0 := by have h' := hrow ⟨2, by omega⟩; rw [finSum_3] at h'; simp only [sub, mat123, Field.zero_mul, Field.add_zero] at h'; exact h'
  have hx0 : x0 = 0 := by rw [hx1, Field.mul_zero, Field.add_zero] at r2; rcases Field.mul_eq_zero r2 with hz | hz; exact absurd hz hc2; exact hz
  intro j; rcases j with ⟨jv, hj⟩; match jv with | 0 => exact hx0 | 1 => exact hx1 | 2 => exact hx2

end Slice123

end MonomialRank
