import Lower
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

def Roots (F : Type u) [Field F] (b : Hist n) :=
  ∃ t : (i : Fin n) → Fin (b i + 1) → F,
    (∀ i j k, j ≠ k → t i j ≠ t i k) ∧ ∀ i j, Field.pow (t i j) (b i+1) = 1
theorem upper (a : Nat) (b : Hist n) (mn : ∀ i, a ≤ b i) (roots : Roots F b) :
    HasSymRank (monomialTensor (F:=F) (d:=a+finSumNat n b) (consExp a b)) (prodTail b) := by
  obtain ⟨t,hd,hu⟩ := roots
  refine ⟨prodWeight n b t,prodVec n b t,fun w => ?_⟩
  let m := fun i : Fin n => countVal w i.succ
  let G := fun i => divDiff (b i) (t i) (fun x => Field.pow x (m i))
  have hr : finSum (prodTail b) (fun r => prodWeight n b t r * symPower (prodVec n b t r) w) =
      finProd n G := by
    unfold G;rw [← prodSum_factor n b t m]
    apply finSum_congr;intro r
    erw [symPower_eq_prod_pow,finProd_succ_first,prodVec_zero,Field.pow_one_base,Field.one_mul]
  rw [hr]
  have tot : countVal w 0 + finSumNat n m = a+finSumNat n b := by
    have h := countVal_sum w;rw [finSumNat_succ_first] at h;exact h
  by_cases ok : ∀ i, m i = b i
  · rw [finSumNat_congr ok] at tot
    have e (i : Fin (n+1)) : countVal w i = consExp a b i := by
      cases i using Fin.cases with
      | zero => change countVal w 0 = a;omega
      | succ i => rw [consExp_succ];exact ok i
    rw [(monomialTensor_eq_one_iff _ _).mpr e]
    exact (finProd_const_one n).symm.trans (finProd_congr (fun i => by
      unfold G;rw [ok];exact (divDiff_pow_eq _ _ (hd i)).symm))
  rw [(monomialTensor_eq_zero_iff _ _).mpr (fun h => ok (fun i => (h i.succ).trans (consExp_succ a b i)))]
  symm
  by_cases low : ∀ i, b i ≤ m i
  · obtain ⟨i,g⟩ := Classical.not_forall.mp ok
    apply finProd_eq_zero_of_exists (j:=i)
    have bnd (j) : b j + (if j=i then m i-b i else 0) ≤ m j := by
      by_cases e : j=i
      · subst j;have := low i;simp;omega
      simpa [e] using low j
    have s := finSumNat_le_of_le bnd
    rw [finSumNat_add,finSumNat_ite_eq i (fun _ => m i-b i)] at s
    have le := low i;have mi := mn i
    let q := m i-(b i+1)
    have eq : m i = b i+1+q := by unfold q;omega
    have lt : q < b i := by unfold q;omega
    have y : G i = divDiff (b i) (t i) (fun x => Field.pow x q) := by
      unfold G divDiff;apply finSum_congr;intro j
      dsimp only;rw [eq,Field.pow_add,hu,Field.one_mul]
    exact y.trans (divDiff_pow_lt _ _ _ (hd i) lt)
  obtain ⟨i,g⟩ := Classical.not_forall.mp low
  exact finProd_eq_zero_of_exists (j:=i) (divDiff_pow_lt _ _ _ (hd i) (by omega))

def Exact (T : Tensor F k n) (q : Nat) :=
  HasSymRank T q ∧ HasTensorRank T q ∧ ∀ r, HasTensorRank T r → q ≤ r

theorem close (a : Nat) (b : Hist n) (ha : 0<a)
    (up : HasSymRank (monomialTensor (F:=F) (d:=a+finSumNat n b) (consExp a b)) (prodTail b)) :
    Exact (monomialTensor (F:=F) (d:=a+finSumNat n b) (consExp a b)) (prodTail b) := by
  refine ⟨up,?_,fun _ => general_monomial_rank_lower_bound _ _ ha⟩
  generalize e : a + finSumNat n b = k at *
  cases k with
  | zero => omega
  | succ k => exact hasTensorRank_of_hasSymRank up

theorem general_monomial_comon_equality (a : Nat) (b : Hist n) (ha : 0<a)
    (mn : ∀ i, a ≤ b i) (roots : Roots F b) :
    Exact (monomialTensor (F:=F) (d:=a+finSumNat n b) (consExp a b)) (prodTail b) :=
  close a b ha (upper a b mn roots)

end
end Mix
