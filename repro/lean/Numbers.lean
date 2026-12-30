import Upper
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

theorem enum (n k : Nat) : ∃ r, ∃ e : Fin r → Wd n k,
    (∀ w, ∃ i, e i = w) ∧ ∀ i j, e i = e j → i=j := by
  induction k with
  | zero =>
    exact ⟨1,fun _ i => Fin.elim0 i,fun w => ⟨0,funext (fun i => Fin.elim0 i)⟩,
      fun i j _ => Fin.ext (by omega)⟩
  | succ k ih =>
    obtain ⟨r,e,s,h⟩ := ih
    refine ⟨n*r,fun i => consFin (finToProd n r i).1 (e (finToProd n r i).2),?_,?_⟩
    · intro w
      obtain ⟨j,t⟩ := s (fun u => w u.succ)
      refine ⟨prodToFin n r (w 0,j),?_⟩
      dsimp only;rw [finToProd_prodToFin];dsimp only;rw [t]
      funext i;cases i using Fin.cases with
      | zero => exact consFin_zero _ _
      | succ i => exact consFin_succ _ _ _
    · intro i j g
      have p : finToProd n r i = finToProd n r j := by
        apply Prod.ext
        · exact congrFun g 0
        apply h;funext t;simpa only [consFin_succ] using congrFun g t.succ
      exact (prodToFin_finToProd n r i).symm.trans ((congrArg _ p).trans (prodToFin_finToProd n r j))
theorem finite (T : Tensor F (k+1) n) : ∃ r, HasTensorRank T r := by
  classical
  obtain ⟨r,e,s,h⟩ := enum n (k+1)
  refine ⟨r,hasTensorRank_of_weighted (fun i => T (e i))
    (fun i t j => if j=e i t then 1 else 0) ?_⟩
  intro w
  obtain ⟨i,rfl⟩ := s w
  rw [← finSum_ite_eq r i (fun j => T (e j))] -- rewrite only the left
  apply finSum_congr;intro j
  by_cases g : j=i
  · subst j;simp only [pureTensor,↓reduceIte,finProd_const_one,Field.mul_one]
  have ne : ∃ t, e i t ≠ e j t := Classical.byContradiction (fun x =>
    g (h j i (funext (fun t => Classical.byContradiction (fun a => x ⟨t,Ne.symm a⟩)))))
  obtain ⟨t,u⟩ := ne
  have z : pureTensor (fun l a => if a=e j l then (1:F) else 0) (e i) = 0 :=
    finProd_eq_zero_of_exists (j:=t) (by simp [u])
  simp only [g,↓reduceIte,z,Field.mul_zero]

theorem minimal (p : Nat → Prop) (h : ∃ r, p r) : ∃ r, p r ∧ ∀ s, p s → r ≤ s := by
  obtain ⟨r,t⟩ := h
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases g : ∀ s, p s → r ≤ s
    · exact ⟨r,t,g⟩
    obtain ⟨s,q⟩ := Classical.not_forall.mp g
    obtain ⟨v,b⟩ := Classical.not_imp.mp q
    exact ih s (by omega) v
def tensorRank (T : Tensor F k n) := open Classical in
  if h : ∃ r, HasTensorRank T r then Classical.choose (minimal _ h) else 0
theorem rank_spec (T : Tensor F k n) (hk : 0<k) :
    HasTensorRank T (tensorRank T) ∧ ∀ r, HasTensorRank T r → tensorRank T ≤ r := by
  cases k with
  | zero => omega
  | succ k =>
    have h := finite T
    unfold tensorRank;rw [dite_eq_left h];exact Classical.choose_spec (minimal _ h)
def entries (xs : List Nat) : Hist xs.length := fun i => xs.get i
def prod_tail (xs : List Nat) := prodTail (entries xs)
def D (F : Type u) [Field F] (a : Nat) (xs : List Nat) :=
  monomialTensor (F:=F) (d:=a+finSumNat _ (entries xs)) (consExp a (entries xs))
theorem rank_list (F : Type u) [Field F] (a : Nat) (xs : List Nat) (ha : 0<a) :
    prod_tail xs ≤ tensorRank (D F a xs) :=
  general_monomial_rank_lower_bound a (entries xs) ha (rank_spec (D F a xs) (by omega)).1
theorem equality_list (F : Type u) [Field F] (a : Nat) (xs : List Nat) (ha : 0<a)
    (mn : ∀ i, a ≤ entries xs i) (roots : Roots F (entries xs)) :
    tensorRank (D F a xs) = prod_tail xs ∧ Exact (D F a xs) (prod_tail xs) := by
  have h := general_monomial_comon_equality a _ ha mn roots
  exact ⟨Nat.le_antisymm ((rank_spec _ (by omega)).2 _ h.2.1) (rank_list F a xs ha), h⟩

-- Coefficient of the commutative diagonal evaluated by collecting words.
def coeff (e : Fin r → Wd n k) (T : Tensor F k n) (b : Hist n) :=
  open Classical in finSum r (fun i => if ∀ j, countVal (e i) j = b j then T (e i) else 0)
def multi (e : Fin r → Wd n k) (b : Hist n) :=
  cardFin r (fun i => ∀ j, countVal (e i) j = b j)
theorem collect (e : Fin r → Wd n k) (a b : Hist n) :
    coeff e (monomialTensor (F:=F) a) b =
      open Classical in if a=b then Field.ofNat (multi e a) else 0 := by
  classical
  by_cases g : a=b
  · subst b
    have h : ∀ (m : Nat) (P : Fin m → Prop),
        finSum m (fun i => if P i then (1:F) else 0) = Field.ofNat (cardFin m P) := by
      intro m;induction m with
      | zero => intro P;rfl
      | succ m ih =>
        intro P;rw [finSum_succ,cardFin_succ,ih,Field.ofNat_add]
        split <;> simp [Field.ofNat_one,Field.ofNat_zero]
    simp only [coeff,multi,monomialTensor,↓reduceIte]
    rw [← h];apply finSum_congr;intro i;split <;> simp_all
  · simp only [g,↓reduceIte,coeff]
    rw [← finSum_const_zero r];apply finSum_congr;intro i
    split
    · rename_i p;exact (monomialTensor_eq_zero_iff _ _).mpr (fun q =>
        g (funext (fun j => (q j).symm.trans (p j))))
    · exact finSum_const_zero _

end
end Mix
