import Step
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

def prodTail (b : Hist n) := finProdNat n (fun i => b i + 1)
def wt (b : Hist n) (i : Fin (prodTail b)) := finSumNat n (decodeBox n b i)
def layer (a : Nat) (b : Hist n) (k : Nat) (i : Fin (prodTail b)) :=
  wt b i ≤ k ∧ k ≤ a + wt b i
theorem pack (a : Nat) (b : Hist n) (k : Nat) :
    ∃ B : Fin (cardFin _ (layer a b k)) → Hist (n+1),
    (∀ i, valid (consExp a b) k (B i)) ∧ (∀ i j, B i = B j → i=j) := by
  obtain ⟨e,p,h,_⟩ := cardFin_enum _ (layer a b k)
  refine ⟨fun i => consExp (k-wt b (e i)) (decodeBox n b (e i)),?_,?_⟩
  · intro i
    obtain ⟨hi,hj⟩ := p i
    dsimp only;constructor
    · rw [finSumNat_succ_first,consExp_zero]
      simp only [consExp_succ]
      exact Nat.sub_add_cancel hi
    · intro j;cases j using Fin.cases with
      | zero => change k - wt b (e i) ≤ a;omega
      | succ t => rw [consExp_succ,consExp_succ];exact decodeBox_le _ _ _ _
  · intro i j eq;apply h;apply decodeBox_inj;intro x
    simpa only [consExp_succ] using congrFun eq x.succ

theorem cascade (a : Nat) (b : Hist n) (ha : 0<a)
    (size : k ≤ finSumNat _ (consExp a b))
    {v : Fin r → Fin k → Fin (n+1) → F} (cv : Cover (consExp a b) v) :
    cardFin _ (fun i => wt b i ≤ k) ≤ r := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    obtain ⟨B,ok,inj⟩ := pack a b k
    by_cases g : k < a+1
    · apply Nat.le_trans _ (small cv B ok inj)
      exact cardFin_mono (fun i hi => ⟨hi,by omega⟩)
    obtain ⟨t,e⟩ : ∃ t, k = a+1+t := ⟨k-(a+1),by omega⟩
    subst k
    obtain ⟨q,h,u,sub⟩ := recurrence (l:=a+1) (k:=t) 0 rfl ha cv size B ok inj
    have low := ih t (by omega) (by omega) sub
    have z := cardFin_or_le _ (layer a b (a+1+t)) (fun i => wt b i ≤ t)
    have le : cardFin _ (fun i => wt b i ≤ a+1+t) ≤
        cardFin _ (fun i => layer a b (a+1+t) i ∨ wt b i ≤ t) := by
      apply cardFin_mono
      intro i hi;unfold layer;omega
    omega

theorem rigid {a b : Hist n} (le : ∀ i, b i ≤ a i)
    (e : finSumNat n b = finSumNat n a) (i : Fin n) : b i = a i := by
  by_cases h : b i = a i
  · exact h
  have g (j) : b j + (if j=i then 1 else 0) ≤ a j := by
    by_cases s : j=i
    · subst j;have := le i;simp;omega
    simpa [s] using le j
  have z := finSumNat_le_of_le g
  rw [finSumNat_add,finSumNat_ite_eq i (fun _ => 1)] at z;omega

theorem general_monomial_rank_lower_bound (a : Nat) (b : Hist n) (ha : 0<a)
    (h : HasTensorRank (monomialTensor (F:=F) (d:=a+finSumNat n b) (consExp a b)) r) :
    prodTail b ≤ r := by
  obtain ⟨v,t⟩ := h
  have len : finSumNat _ (consExp a b) = a+finSumNat n b := by
    rw [finSumNat_succ_first,consExp_zero];simp only [consExp_succ]
  have cv : Cover (consExp a b) v := by
    intro w z
    have e : w = consExp a b := funext (rigid z.2 (z.1.trans len.symm))
    subst w
    exact ⟨fun _ => 1,fun u => by rw [t];simp only [val,Field.one_mul]⟩
  have bd := cascade a b ha (Nat.le_of_eq len.symm) cv
  rw [← cardFin_true (prodTail b)]
  apply Nat.le_trans _ bd
  exact cardFin_mono (fun i _ => Nat.le_trans (finSumNat_le_of_le (decodeBox_le n b i)) (Nat.le_add_left _ _))

end
end Mix
