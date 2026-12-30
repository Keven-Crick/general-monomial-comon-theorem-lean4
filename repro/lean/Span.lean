import MonomialRank
open MonomialRank
namespace Split
noncomputable section
variable {F : Type} [Field F] {n r m : Nat}
set_option maxHeartbeats 3000000
def ip (u v : Fin r → F) := finSum r (fun j => u j * v j)
theorem flip (u v : Fin r → F) : ip u v = ip v u :=
  finSum_congr (fun _ => Field.mul_comm _ _)
def Indep (P : Fin m → Fin r → F) :=
  ∀ c : Fin m → F, (∀ j, finSum m (fun i => c i * P i j) = 0) → ∀ i, c i = 0
theorem count {P : Fin m → Fin r → F} (h : Indep P) : m ≤ r := by
  apply Nat.le_of_not_lt;intro lt
  obtain ⟨c,⟨i,hi⟩,hc⟩ := exists_nonzero_kernel_field r m lt (fun j i => P i j)
  exact hi (h c (fun j => (finSum_congr (fun _ => Field.mul_comm _ _)).trans (hc j)) i)
theorem test {P : Fin m → Fin r → F} (c : Fin m → F)
    (v : Fin r → F) :
    ip (fun j => finSum m (fun i => c i * P i j)) v =
    finSum m (fun i => c i * ip (P i) v) := by
  unfold ip
  simp only [← finSum_mul_right,← finSum_mul_left,Field.mul_assoc]
  exact finSum_swap _ _ _
def join (P : Fin m → Fin r → F) (Q : Fin n → Fin r → F) (i : Fin (m+n)) :=
  if h : i.val < m then P ⟨i.val,h⟩ else Q ⟨i.val-m,by omega⟩
theorem grow {P : Fin m → Fin r → F} (hp : Indep P)
    (Q Z : Fin n → Fin r → F) (off : ∀ i j, ip (P i) (Z j) = 0)
    (cross : ∀ i j, i ≠ j → ip (Q i) (Z j) = 0)
    (diag : ∀ j, ip (Q j) (Z j) ≠ 0) : Indep (join P Q) := by
  intro c h
  let a := fun i : Fin m => c ⟨i.val,by omega⟩
  let b := fun j : Fin n => c ⟨m+j.val,by omega⟩
  have eq (j) : finSum m (fun i => a i * P i j) + finSum n (fun i => b i * Q i j) = 0 := by
    have u := h j
    rw [finSum_add_split] at u
    simpa only [join,Fin.isLt,↓reduceDIte,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceDIte,
      Nat.add_sub_cancel_left] using u
  have bz (k) : b k = 0 := by
    have E : ip (fun j => finSum m (fun i => a i * P i j)) (Z k) +
        ip (fun j => finSum n (fun i => b i * Q i j)) (Z k) = 0 := by
      unfold ip;rw [← finSum_add];simp only [← Field.right_distrib,eq,Field.zero_mul,finSum_const_zero]
    rw [test (P:=P),test (P:=Q)] at E
    simp only [off,Field.mul_zero,finSum_const_zero,Field.zero_add] at E
    have U : b k * ip (Q k) (Z k) = 0 := by
      rw [← finSum_ite_eq n k (fun i => b i * ip (Q i) (Z k))]
      refine Eq.trans (finSum_congr ?_) E
      intro i;by_cases g : i=k
      · simp [g]
      · simp [g,cross i k g,Field.mul_zero]
    exact (Field.mul_eq_zero U).resolve_right (diag k)
  have az := hp a (fun j => by simpa only [bz,Field.zero_mul,finSum_const_zero,Field.add_zero] using eq j)
  intro i
  by_cases u : i.val < m
  · exact az ⟨i.val,u⟩
  · let j : Fin n := ⟨i.val-m,by omega⟩
    have E : i = (⟨m+j.val,by omega⟩ : Fin (m+n)) := Fin.ext (by dsimp [j];omega)
    rw [E];exact bz j
def unit (i j : Fin r) : F := if j=i then 1 else 0
theorem pick (i : Fin r) (v : Fin r → F) : ip (unit i) v = v i := by
  unfold ip;rw [← finSum_ite_eq r i v]
  apply finSum_congr;intro j;by_cases h : j=i <;> simp [unit,h,Field.one_mul,Field.zero_mul]
theorem assemble (P Q : Fin m → Fin r → F) (A B : Fin n → Fin r → F)
    (l t : Fin n → Fin r)
    (eye : ∀ i j, ip (P i) (Q j) = if i=j then 1 else 0)
    (ld : ∀ i, A i (l i) ≠ 0) (lo : ∀ i j, i≠j → A i (l j)=0)
    (rd : ∀ i, B i (t i) ≠ 0) (ro : ∀ i j, i≠j → B i (t j)=0)
    (ap : ∀ i j, ip (A i) (Q j)=0) (bp : ∀ i j, ip (B i) (P j)=0)
    (ab : ∀ i j, ip (A i) (B j)=0) : n+m+n ≤ r := by
  have ha : Indep A := by
    intro c h i
    have z := h (l i)
    have e : c i * A i (l i) = 0 := by
      rw [← finSum_ite_eq n i (fun j => c j * A j (l i))]
      refine Eq.trans (finSum_congr ?_) z
      intro j;by_cases g : j=i
      · simp [g]
      · simp [g,lo j i g,Field.mul_zero]
    exact (Field.mul_eq_zero e).resolve_right (ld i)
  have h := grow ha P Q ap (fun i j g => by simp [eye,g])
    (fun j => by simp [eye,Field.one_ne_zero])
  refine count (grow h (fun i => unit (t i)) B ?_ ?_ ?_)
  · intro i j;unfold join;split
    · exact ab _ _
    · rw [flip];exact bp _ _
  · intro i j ne;rw [pick];exact ro j i (Ne.symm ne)
  · intro i;rw [pick];exact rd i
end
end Split
