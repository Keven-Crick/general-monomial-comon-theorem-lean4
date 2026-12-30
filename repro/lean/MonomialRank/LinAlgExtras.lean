import MonomialRank.Tensor

/-!
# Linear-Algebra & Counting Extras (`dotF`, `dual_basis_swap`, `cardFin_inBasis`)

Reusable pure-`Init` Lean `4.37.0` helpers shared by `Order5Exact`, `Order6Branch1`, and `Order6Exact`.
-/

namespace MonomialRank

section LinAlgExtras

variable {F : Type} [Field F]

def dotF {m : Nat} (c v : Fin m → F) : F :=
  finSum m (fun a => c a * v a)

theorem dotF_add_left {m : Nat} (c1 c2 v : Fin m → F) :
    dotF (fun a => c1 a + c2 a) v = dotF c1 v + dotF c2 v := by
  unfold dotF
  rw [← finSum_add]
  apply finSum_congr; intro a; rw [Field.right_distrib]

theorem dotF_sub_left {m : Nat} (c1 c2 v : Fin m → F) :
    dotF (fun a => c1 a - c2 a) v = dotF c1 v - dotF c2 v := by
  unfold dotF
  rw [← finSum_sub]
  apply finSum_congr; intro a; rw [Field.sub_mul]

theorem dotF_scale_left {m : Nat} (s : F) (c v : Fin m → F) :
    dotF (fun a => s * c a) v = s * dotF c v := by
  unfold dotF
  rw [← finSum_mul_left]
  apply finSum_congr; intro a; rw [Field.mul_assoc]

theorem dotF_neg_left {m : Nat} (c v : Fin m → F) :
    dotF (fun a => -c a) v = -dotF c v := by
  unfold dotF
  rw [← finSum_neg]
  apply finSum_congr; intro a; rw [Field.neg_mul]

theorem cardFin_split_idx_of_true {n : Nat} {P : Fin n → Prop} {j : Fin n} (hj : P j) :
    cardFin n P = cardFin n (fun i => P i ∧ i ≠ j) + 1 := by
  have h := cardFin_split_idx j P
  simp only [hj, ↓reduceIte] at h
  exact h

theorem cardFin_or_disj {n : Nat} (P Q : Fin n → Prop) (hd : ∀ r, ¬ (P r ∧ Q r)) :
    cardFin n (fun r => P r ∨ Q r) = cardFin n P + cardFin n Q := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    rw [cardFin_succ, cardFin_succ, cardFin_succ, ihn _ _ (fun r => hd r.castSucc)]
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ <;> by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩
    · exact absurd ⟨hp, hq⟩ (hd ⟨n, Nat.lt_succ_self n⟩)
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]

/-- Reusable cardinality of the image of an injective `idx : Fin m → Fin R`. -/
theorem cardFin_inBasis {R m : Nat} (idx : Fin m → Fin R)
    (hinj : ∀ m1 m2 : Fin m, idx m1 = idx m2 → m1 = m2) :
    cardFin R (fun r => ∃ k : Fin m, idx k = r) = m := by
  apply Nat.le_antisymm
  · obtain ⟨en, hp_en, hinj_en, _⟩ := cardFin_enum R (fun r => ∃ k : Fin m, idx k = r)
    let toM : Fin (cardFin R (fun r => ∃ k : Fin m, idx k = r)) → Fin m := fun s => Classical.choose (hp_en s)
    have htoM_spec : ∀ s, idx (toM s) = en s := fun s => Classical.choose_spec (hp_en s)
    have htoM_inj : ∀ s1 s2, toM s1 = toM s2 → s1 = s2 := fun s1 s2 h =>
      hinj_en s1 s2 (by rw [← htoM_spec s1, ← htoM_spec s2, h])
    have hle := le_cardFin_of_inj (fun _ : Fin m => True) toM (fun _ => trivial) htoM_inj
    rw [cardFin_true] at hle; exact hle
  · exact le_cardFin_of_inj (fun r => ∃ k : Fin m, idx k = r) idx (fun k => ⟨k, rfl⟩) hinj

/-- If `P` holds on `2` distinct basis elements `idx m1, idx m2`, non-basis elements in `P` satisfy `+ 2 ≤ cap`. -/
theorem cardFin_nonbasis_sub2 {R m cap : Nat} (idx : Fin m → Fin R)
    (hinj : ∀ a b, idx a = idx b → a = b) (P : Fin R → Prop)
    (m1 m2 : Fin m) (hm12 : m1 ≠ m2)
    (hcap : cardFin R P ≤ cap) (z1 : P (idx m1)) (z2 : P (idx m2)) :
    cardFin R (fun r => (¬ ∃ k : Fin m, idx k = r) ∧ P r) + 2 ≤ cap := by
  have hsp1 := cardFin_split_idx_of_true (P := P) z1
  have hne : idx m2 ≠ idx m1 := fun h => hm12 (hinj m2 m1 h).symm
  have hsp2 := cardFin_split_idx_of_true (P := fun r => P r ∧ r ≠ idx m1) ⟨z2, hne⟩
  have hmono : cardFin R (fun r => (¬ ∃ k : Fin m, idx k = r) ∧ P r) ≤
               cardFin R (fun r => (P r ∧ r ≠ idx m1) ∧ r ≠ idx m2) := by
    apply cardFin_mono; rintro r ⟨hnb, hp⟩
    exact ⟨⟨hp, fun h => hnb ⟨m1, h.symm⟩⟩, fun h => hnb ⟨m2, h.symm⟩⟩
  omega

/-- If `P` holds on `3` distinct basis elements `idx m1, idx m2, idx m3`, non-basis elements in `P` satisfy `+ 3 ≤ cap`. -/
theorem cardFin_nonbasis_sub3 {R m cap : Nat} (idx : Fin m → Fin R)
    (hinj : ∀ a b, idx a = idx b → a = b) (P : Fin R → Prop)
    (m1 m2 m3 : Fin m) (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3)
    (hcap : cardFin R P ≤ cap) (z1 : P (idx m1)) (z2 : P (idx m2)) (z3 : P (idx m3)) :
    cardFin R (fun r => (¬ ∃ k : Fin m, idx k = r) ∧ P r) + 3 ≤ cap := by
  have hsp1 := cardFin_split_idx_of_true (P := P) z1
  have hn21 : idx m2 ≠ idx m1 := fun h => h12 (hinj m2 m1 h).symm
  have hsp2 := cardFin_split_idx_of_true (P := fun r => P r ∧ r ≠ idx m1) ⟨z2, hn21⟩
  have hn31 : idx m3 ≠ idx m1 := fun h => h13 (hinj m3 m1 h).symm
  have hn32 : idx m3 ≠ idx m2 := fun h => h23 (hinj m3 m2 h).symm
  have hsp3 := cardFin_split_idx_of_true
    (P := fun r => (P r ∧ r ≠ idx m1) ∧ r ≠ idx m2) ⟨⟨z3, hn31⟩, hn32⟩
  have hmono : cardFin R (fun r => (¬ ∃ k : Fin m, idx k = r) ∧ P r) ≤
               cardFin R (fun r => ((P r ∧ r ≠ idx m1) ∧ r ≠ idx m2) ∧ r ≠ idx m3) := by
    apply cardFin_mono; rintro r ⟨hnb, hp⟩
    exact ⟨⟨⟨hp, fun h => hnb ⟨m1, h.symm⟩⟩, fun h => hnb ⟨m2, h.symm⟩⟩, fun h => hnb ⟨m3, h.symm⟩⟩
  omega

/-- Replacing basis vector `idx i0` by `y` (when `dotF (f i0) (p y) ≠ 0`) produces an explicit
updated dual basis `f'` satisfying both left and right biorthogonality! -/
theorem dual_basis_swap {R m : Nat} {p : Fin R → Fin m → F}
    {idx : Fin m → Fin R} {f : Fin m → Fin m → F}
    (hf_left : ∀ i j : Fin m, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (hf_right : ∀ a b : Fin m, finSum m (fun i => p (idx i) a * f i b) = if a = b then 1 else 0)
    (i0 : Fin m) (y : Fin R) (hα0 : dotF (f i0) (p y) ≠ 0) :
    let α0 := dotF (f i0) (p y)
    let idx' : Fin m → Fin R := fun j => if j = i0 then y else idx j
    let f' : Fin m → Fin m → F := fun j a =>
      if j = i0 then Field.inv α0 * f i0 a
      else f j a - (dotF (f j) (p y) * Field.inv α0) * f i0 a
    (∀ i j : Fin m, dotF (f' i) (p (idx' j)) = if i = j then 1 else 0) ∧
    (∀ a b : Fin m, finSum m (fun i => p (idx' i) a * f' i b) = if a = b then 1 else 0) := by
  intro α0 idx' f'
  have hleft : ∀ i j : Fin m, dotF (f' i) (p (idx' j)) = if i = j then 1 else 0 := by
    intro i j
    by_cases hi : i = i0
    · subst hi
      have hfi : f' i = fun a => Field.inv α0 * f i a := by funext a; simp [f']
      rw [hfi, dotF_scale_left]
      by_cases hj : j = i
      · subst hj
        have hid : idx' j = y := by simp [idx']
        rw [hid]; simp only [↓reduceIte]; exact Field.inv_mul_cancel hα0
      · have hid : idx' j = idx j := by simp [idx', hj]
        have hij : i ≠ j := Ne.symm hj
        rw [hid, hf_left i j]; simp [hij, Field.mul_zero]
    · have hfi : f' i = fun a => f i a - (dotF (f i) (p y) * Field.inv α0) * f i0 a := by
        funext a; simp [f', hi]
      rw [hfi, dotF_sub_left, dotF_scale_left]
      by_cases hj : j = i0
      · subst hj
        have hid : idx' j = y := by simp [idx']
        rw [hid]; simp only [hi, ↓reduceIte]
        change dotF (f i) (p y) - (dotF (f i) (p y) * Field.inv α0) * α0 = 0
        rw [Field.mul_assoc, Field.inv_mul_cancel hα0, Field.mul_one, Field.sub_self]
      · have hid : idx' j = idx j := by simp [idx', hj]
        have hi0j : i0 ≠ j := Ne.symm hj
        rw [hid, hf_left i j, hf_left i0 j]
        simp only [hi0j, ↓reduceIte, Field.mul_zero, Field.sub_zero]
  refine ⟨hleft, fun a b => ?_⟩
  have hpy : finSum m (fun i => p (idx i) a * dotF (f i) (p y)) = p y a := by
    have h1 : finSum m (fun i => p (idx i) a * dotF (f i) (p y)) =
              finSum m (fun i => finSum m (fun c => (p (idx i) a * f i c) * p y c)) := by
      apply finSum_congr; intro i; unfold dotF; rw [← finSum_mul_left]
      apply finSum_congr; intro c; rw [Field.mul_assoc]
    rw [h1, finSum_swap]
    have h2 : ∀ c : Fin m, finSum m (fun i => (p (idx i) a * f i c) * p y c) =
              if c = a then p y c else 0 := by
      intro c; rw [finSum_mul_right, hf_right a c]
      by_cases hca : c = a
      · subst hca; simp [Field.one_mul]
      · have hac : a ≠ c := Ne.symm hca; simp [hac, hca, Field.zero_mul]
    rw [finSum_congr h2, finSum_ite_eq m a (fun c => p y c)]
  have hdiff : finSum m (fun i => p (idx' i) a * f' i b) -
               finSum m (fun i => p (idx i) a * f i b) = 0 := by
    rw [← finSum_sub]
    have hterm : ∀ i : Fin m,
        p (idx' i) a * f' i b - p (idx i) a * f i b =
        (if i = i0 then p y a * (Field.inv α0 * f i0 b) else 0) -
        (p (idx i) a * dotF (f i) (p y)) * (Field.inv α0 * f i0 b) := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have hid : idx' i = y := by simp [idx']
        have hfi : f' i b = Field.inv α0 * f i b := by simp [f']
        rw [hid, hfi]; simp only [↓reduceIte]
        have hc : (p (idx i) a * α0) * (Field.inv α0 * f i b) = p (idx i) a * f i b := by
          have h1 : (p (idx i) a * α0) * (Field.inv α0 * f i b) =
                    p (idx i) a * ((α0 * Field.inv α0) * f i b) := by ac_rfl
          rw [h1, Field.mul_inv_cancel α0 hα0, Field.one_mul]
        change p y a * (Field.inv α0 * f i b) - p (idx i) a * f i b =
               p y a * (Field.inv α0 * f i b) - (p (idx i) a * α0) * (Field.inv α0 * f i b)
        rw [hc]
      · have hid : idx' i = idx i := by simp [idx', hi]
        have hfi : f' i b = f i b - (dotF (f i) (p y) * Field.inv α0) * f i0 b := by
          simp [f', hi]
        rw [hid, hfi]; simp only [hi, ↓reduceIte]
        rw [Field.mul_sub, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.zero_sub]
        have h1 : p (idx i) a * f i b + -(p (idx i) a * (dotF (f i) (p y) * Field.inv α0 * f i0 b)) +
                  -(p (idx i) a * f i b) =
                  (p (idx i) a * f i b + -(p (idx i) a * f i b)) +
                  -(p (idx i) a * (dotF (f i) (p y) * Field.inv α0 * f i0 b)) := by ac_rfl
        rw [h1, Field.add_neg_cancel, Field.zero_add]
        congr 1; ac_rfl
    rw [finSum_congr hterm, finSum_sub,
        finSum_ite_eq m i0 (fun _ => p y a * (Field.inv α0 * f i0 b)),
        finSum_mul_right, hpy, Field.sub_self]
  rw [Field.eq_of_sub_eq_zero hdiff, hf_right a b]

end LinAlgExtras

end MonomialRank
