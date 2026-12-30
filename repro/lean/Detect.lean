import Span
open MonomialRank
namespace Split
noncomputable section
variable {F : Type} [Field F] {n r : Nat}
set_option maxHeartbeats 4000000
abbrev Half (F : Type) (r n : Nat) := Fin r → Fin 3 → Fin n → F
def pair (L : Half F r n) (a b : Fin n) (j : Fin r) := L j 0 a * L j 1 b
def row (L : Half F r n) (a b z : Fin n) (j : Fin r) := pair L a b j * L j 2 z
def defect (L : Half F r n) (a b : Fin n) (j : Fin r) :=
  if a=b then pair L a b j else pair L a b j - pair L b a j
def Hit (L : Half F r n) (s : Fin n → Prop) (j : Fin r) :=
  ∃ a b, s a ∧ defect L a b j ≠ 0
def Rel (L : Half F r n) (s : Fin n → Prop) (v : Fin r → F) :=
  ∀ a b z, s a → ip (fun j => defect L a b j * L j 2 z) v = 0
def Test (L : Half F r n) (v : Fin r → F) :=
  ∀ a b z, ip (row L a b z) v = 0
theorem miss (L : Half F r n) (s : Fin n → Prop) (j : Fin r)
    (h : ¬ Hit L s j) (a b : Fin n) (ha : s a) : pair L a b j = 0 := by
  have e (b) : defect L a b j = 0 := Classical.byContradiction (fun k => h ⟨a,b,ha,k⟩)
  by_cases g : a=b
  · simpa [defect,g] using e b
  have d := e a
  simp only [defect,↓reduceIte,pair] at d
  have t := e b
  rw [defect, ite_eq_right g] at t
  rcases Field.mul_eq_zero d with u | u
  · simp [pair,u,Field.zero_mul]
  · rw [Field.eq_of_sub_eq_zero t];simp [pair,u,Field.mul_zero]
theorem rel (L : Half F r n) (s : Fin n → Prop) (v : Fin r → F)
    (xx : ∀ a z, s a → ip (row L a a z) v = 0)
    (sk : ∀ a b z, ip (row L a b z) v = ip (row L b a z) v) : Rel L s v := by
  intro a b z ha
  by_cases h : a=b
  · subst b;simp only [defect,↓reduceIte];exact xx a z ha
  simp only [defect,h,↓reduceIte,ip,Field.sub_mul,finSum_sub]
  exact Field.sub_eq_zero_of_eq (sk a b z)
theorem test_rel {L : Half F r n} (s : Fin n → Prop) {v : Fin r → F}
    (t : Test L v) : Rel L s v :=
  rel L s v (fun a z _ => t a a z) (fun a b z => (t a b z).trans (t b a z).symm)
theorem detect (L : Half F r n) (s : Fin n → Prop)
    (supply : ∀ x : Fin n, ∃ (a b : Fin n) (v : Fin r → F), s a ∧
      ∀ z : Fin n, ip (row L a b z) v = if z=x then 1 else 0) :
    ∃ (A : Fin n → Fin r → F) (l : Fin n → Fin r),
      (∀ i, A i (l i) ≠ 0) ∧ (∀ i j, i≠j → A i (l j)=0) ∧
      ∀ i v, Rel L s v → ip (A i) v = 0 := by
  classical
  let p := fun j z => if Hit L s j then L j 2 z else 0
  have span : ∀ c : Fin n → F, (∀ j, ip c (p j) = 0) → ∀ x, c x = 0 := by
    intro c hc x
    obtain ⟨a,b,v,sa,e⟩ := supply x
    have h (j) : finSum n (fun i => c i * row L a b i j) = 0 := by
      by_cases u : Hit L s j
      · have t := hc j
        simp only [ip,p,u,↓reduceIte] at t
        simp only [row,← Field.mul_assoc]
        simp only [Field.mul_comm (c _) (pair _ _ _ _),Field.mul_assoc,finSum_mul_left,t,Field.mul_zero]
      · simp only [row,miss L s j u a b sa,Field.zero_mul,Field.mul_zero,finSum_const_zero]
    have t := test (P:=row L a b) c v
    simp only [e] at t; simp only [h,ip,Field.zero_mul,finSum_const_zero] at t
    rw [← finSum_ite_eq n x c]
    refine Eq.trans (finSum_congr ?_) t.symm
    intro i;by_cases g : i=x <;> simp [g,Field.mul_zero,Field.mul_one]
  obtain ⟨l,f,hf,_⟩ := exists_basis_and_dual p span
  have good (j) : Hit L s (l j) := by
    apply Classical.byContradiction;intro hn
    have h := hf j j
    simp only [p,hn,↓reduceIte,Field.mul_zero,finSum_const_zero] at h
    exact Field.one_ne_zero h.symm
  have hdual (i j) : ip (f i) (L (l j) 2) = if i=j then 1 else 0 := by
    simpa only [p,good,↓reduceIte,ip] using hf i j
  let a := fun j => Classical.choose (good j)
  let b := fun j => Classical.choose (Classical.choose_spec (good j))
  have spec (j) : s (a j) ∧ defect L (a j) (b j) (l j) ≠ 0 :=
    Classical.choose_spec (Classical.choose_spec (good j))
  let A := fun i j => defect L (a i) (b i) j * ip (f i) (L j 2)
  refine ⟨A,l,?_,?_,?_⟩
  · intro i;simpa only [A,hdual,↓reduceIte,Field.mul_one] using (spec i).2
  · intro i j g;simp [A,hdual,g,Field.mul_zero]
  · intro i v t
    let M := fun z j => defect L (a i) (b i) j * L j 2 z
    have E : A i = fun j => finSum n (fun z => f i z * M z j) := by
      funext j
      unfold A ip M
      rw [← finSum_mul_left]
      apply finSum_congr;intro z;ac_rfl
    rw [E,test (P:=M)]
    have e (z) : ip (M z) v = 0 := t _ _ z (spec i).1
    simp only [e,Field.mul_zero,finSum_const_zero]
end
end Split
