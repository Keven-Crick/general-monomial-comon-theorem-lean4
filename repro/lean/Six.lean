import Detect
open MonomialRank
namespace Split
noncomputable section
variable {F : Type} [Field F] {n r m : Nat}
set_option maxHeartbeats 6000000
abbrev Word (n : Nat) := Fin 3 → Fin n
def w (a b c : Fin n) : Word n := fun i => if i.val=0 then a else if i.val=1 then b else c
def val (L : Half F r n) (x : Word n) := row L (x 0) (x 1) (x 2)
def fits (p : Fin n → Nat) (x y : Word n) :=
  ∀ i, countVal x i + countVal y i = p i
instance (p : Fin n → Nat) (x y : Word n) : Decidable (fits p x y) := by
  unfold fits;infer_instance
theorem transposeFits (p : Fin n → Nat) (x y : Word n) :
    fits p x y ↔ fits p y x := by
  unfold fits;simp only [Nat.add_comm (countVal x _)]
theorem relation (p : Fin n → Nat) (L M : Half F r n)
    (h : ∀ x y, ip (val L x) (val M y) = if fits p x y then 1 else 0) (y : Word n) :
    Rel L (fun a => p a=1) (val M y) := by
  have t (a b z) : ip (row L a b z) (val M y) =
      if fits p (w a b z) y then 1 else 0 := h (w a b z) y
  refine rel L _ _ ?_ ?_
  · intro a z ha
    rw [t,ite_eq_right]
    intro g
    have q := g a
    have hz : countVal (w a a z) a ≥ 2 := by
      change 2 ≤ 0 + (if a=a then 1 else 0) + (if a=a then 1 else 0) + (if z=a then 1 else 0)
      simp
    omega
  · intro a b z
    have eq : fits p (w a b z) y ↔ fits p (w b a z) y := by
      have e (i) : countVal (w a b z) i = countVal (w b a z) i := by
        change 0+(if a=i then 1 else 0)+(if b=i then 1 else 0)+(if z=i then 1 else 0) =
          0+(if b=i then 1 else 0)+(if a=i then 1 else 0)+(if z=i then 1 else 0)
        omega
      unfold fits;simp only [e]
    rw [t,t];simp only [eq]
def Ready (p : Fin n → Nat) (a b : Fin n → Fin n) (C : Fin n → Word n) :=
  ∀ i, p (a i)=1 ∧ ∀ z, fits p (w (a i) (b i) z) (C i) ↔ z=i
instance (p : Fin n → Nat) (a b : Fin n → Fin n) (C : Fin n → Word n) :
    Decidable (Ready p a b C) := by unfold Ready;infer_instance
theorem side (p : Fin n → Nat) (L M : Half F r n)
    (h : ∀ x y, ip (val L x) (val M y) = if fits p x y then 1 else 0)
    (a b : Fin n → Fin n) (C : Fin n → Word n) (t : Ready p a b C) :
    ∃ (A : Fin n → Fin r → F) (l : Fin n → Fin r),
      (∀ i, A i (l i) ≠ 0) ∧ (∀ i j, i≠j → A i (l j)=0) ∧
      ∀ i v, Rel L (fun u => p u=1) v → ip (A i) v = 0 := by
  apply detect
  intro i
  refine ⟨a i,b i,val M (C i),(t i).1,?_⟩
  intro z
  have g := h (w (a i) (b i) z) (C i)
  rw [show (if fits p (w (a i) (b i) z) (C i) then (1:F) else 0) = (if z=i then 1 else 0)
    from by simp only [(t i).2 z]] at g
  exact g
theorem six (p : Fin n → Nat) (a b : Fin n → Fin n) (C : Fin n → Word n)
    (U V : Fin m → Word n) (t : Ready p a b C)
    (bank : ∀ i j, fits p (U i) (V j) ↔ i=j)
    (h : HasTensorRank (monomialTensor (F:=F) (d:=6) p) r) : n+m+n ≤ r := by
  obtain ⟨v,hv⟩ := h
  let L : Half F r n := fun j i => v j ⟨i.val,by omega⟩
  let M : Half F r n := fun j i => v j ⟨3+i.val,by omega⟩
  have H (x y : Word n) : ip (val L x) (val M y) =
      if fits p x y then 1 else 0 := by
    have eq : ip (val L x) (val M y) = monomialTensor p (appendFin x y) := by
      rw [hv];apply finSum_congr;intro j
      rw [pureTensor_appendFin (v j) x y]
      simp only [pureTensor,finProd,Field.one_mul]
      rfl
    rw [eq];split
    · apply (monomialTensor_eq_one_iff _ _).mpr
      intro i;rw [countVal_appendFin];exact ‹fits p x y› i
    · apply (monomialTensor_eq_zero_iff _ _).mpr
      intro g;apply ‹¬ fits p x y›;intro i;rw [← countVal_appendFin];exact g i
  have G (x y : Word n) : ip (val M x) (val L y) =
      if fits p x y then 1 else 0 := by
    rw [flip,H];simp only [transposeFits p y x]
  obtain ⟨A,l,ld,lo,ap⟩ := side p L M H a b C t
  obtain ⟨B,u,rd,ro,bp⟩ := side p M L G a b C t
  refine assemble (fun i => val L (U i)) (fun i => val M (V i)) A B l u ?_ ld lo rd ro ?_ ?_ ?_
  · intro i j;rw [H];simp only [bank i j]
  · intro i j;exact ap i _ (relation p L M H _)
  · intro i j;exact bp i _ (relation p M L G _)
  · intro i j
    apply ap
    apply test_rel
    intro x y z
    rw [flip]
    exact bp j _ (relation p M L G (w x y z))
end
end Split
