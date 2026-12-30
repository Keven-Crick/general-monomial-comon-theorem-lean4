import Basis
import MonomialRank.FlatteningPlusTwo
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000
theorem productCat {k1 k2 n : Nat} (v : Fin (k1 + k2) → Fin n → F)
    (α : Fin k1 → Fin n) (β : Fin k2 → Fin n) :
    pureTensor v (appendFin α β) =
      pureTensor (fun s : Fin k1 => v ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right k1 k2)⟩) α *
      pureTensor (fun s : Fin k2 => v ⟨k1 + s.val, Nat.add_lt_add_left s.isLt k1⟩) β := by
  unfold pureTensor
  rw [finProd_add_split k1 k2]
  congr 1
  · apply finProd_congr; intro s; unfold appendFin; simp [s.isLt]
  · apply finProd_congr; intro s; unfold appendFin
    have hnot : ¬ (k1 + s.val < k1) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; apply congrArg β; exact Fin.ext (Nat.add_sub_cancel_left k1 s.val)

abbrev Wd (n k : Nat) := Fin k → Fin n
abbrev Hist (n : Nat) := Fin n → Nat
def valid (a : Hist n) (k : Nat) (b : Hist n) :=
  finSumNat n b = k ∧ ∀ i, b i ≤ a i
def Cover (a : Hist n) (v : Fin r → Fin k → Fin n → F) :=
  ∀ b, valid a k b → ∃ c, ∀ w, val (fun j => pureTensor (v j)) c w =
    monomialTensor b w
theorem word {b : Hist n} (e : finSumNat n b = k) :
    ∃ w : Wd n k, ∀ i, countVal w i = b i := by
  subst k; exact ⟨fillModes n b,countVal_fillModes n b⟩
theorem choosePart (a : Hist n) (h : l ≤ finSumNat n a) :
    ∃ w : Wd n l, ∀ i, countVal w i ≤ a i := by
  induction l generalizing a with
  | zero => exact ⟨fun j => Fin.elim0 j,fun _ => Nat.zero_le _⟩
  | succ l ih =>
    have u : ∃ j, 0 < a j := by
      apply Classical.byContradiction;intro g
      have z (i) : a i = 0 := Nat.eq_zero_of_not_pos (fun t => g ⟨i,t⟩)
      rw [finSumNat_congr z,finSumNat_zero] at h;omega
    obtain ⟨j,hj⟩ := u
    let b := fun i => a i - (if i=j then 1 else 0)
    have e (i) : a i = b i + (if i=j then 1 else 0) := by
      by_cases p : i=j <;> simp [b,p] <;> omega
    rw [finSumNat_congr e,finSumNat_add,finSumNat_ite_eq j (fun _ => 1)] at h
    obtain ⟨w,g⟩ := ih b (by omega)
    refine ⟨consFin j w,fun i => ?_⟩
    rw [countVal_consFin,e i];simp only [eq_comm (a:=j) (b:=i)]
    exact Nat.add_le_add_right (g i) _
theorem fill {a b : Hist n} (x : Fin n) (hl : 0 < l) (ok : valid a k b)
    (size : l+k ≤ finSumNat n a) :
    ∃ p : Wd n l, (∀ i, countVal p i + b i ≤ a i) ∧ (b x < a x → 0 < countVal p x) := by
  let c := fun i => a i - b i
  have eq (i) : a i = c i + b i := (Nat.sub_add_cancel (ok.2 i)).symm
  rw [finSumNat_congr eq,finSumNat_add,ok.1] at size
  by_cases y : b x < a x
  · cases l with
    | zero => omega
    | succ l =>
      let t := fun i => c i - (if i=x then 1 else 0)
      have z (i) : c i = t i + (if i=x then 1 else 0) := by
        by_cases q : i=x <;> simp [t,q,c] <;> omega
      rw [finSumNat_congr z,finSumNat_add,finSumNat_ite_eq x (fun _ => 1)] at size
      obtain ⟨p,g⟩ := choosePart (l:=l) t (by omega)
      refine ⟨consFin x p,fun i => ?_,by simp [countVal_consFin]⟩
      rw [countVal_consFin,eq i,z i];simp only [eq_comm (a:=x) (b:=i)]
      exact Nat.add_le_add_right (Nat.add_le_add_right (g i) _) _
  obtain ⟨p,g⟩ := choosePart (l:=l) c (by omega)
  exact ⟨p,fun i => by rw [eq i];exact Nat.add_le_add_right (g i) _,fun u => False.elim (y u)⟩

def headV (v : Fin (l+k) → Fin n → F) (i : Fin l) := v ⟨i.val,by omega⟩
def tailV (v : Fin (l+k) → Fin n → F) (i : Fin k) := v ⟨l+i.val,by omega⟩
def Active (x : Fin n) (v : Fin l → Fin n → F) :=
  ∃ w, 0 < countVal w x ∧ pureTensor v w ≠ 0
theorem slice {a b : Hist n} (x : Fin n) (hl : 0 < l)
    {v : Fin r → Fin (l+k) → Fin n → F} (cv : Cover a v)
    (size : l+k ≤ finSumNat n a) (ok : valid a k b) :
    ∃ c, (∀ z, val (fun j => pureTensor (tailV (l:=l) (k:=k) (v j))) c z = monomialTensor b z) ∧
      (b x < a x → sup (fun j => Active x (headV (l:=l) (k:=k) (v j))) c) := by
  obtain ⟨p,g,mark⟩ := fill x hl ok size
  let h := fun i => countVal p i + b i
  obtain ⟨c,e⟩ := cv h ⟨by unfold h;rw [finSumNat_add,countVal_sum,ok.1],g⟩
  refine ⟨fun j => c j * pureTensor (headV (l:=l) (k:=k) (v j)) p,?_,?_⟩
  · intro z
    have t := e (appendFin p z)
    unfold val at *
    simp only [productCat] at t
    simp only [Field.mul_assoc]
    refine t.trans ?_
    have iff : (∀ i, countVal (appendFin p z) i = h i) ↔ ∀ i, countVal z i = b i := by
      simp only [countVal_appendFin,h,Nat.add_left_cancel_iff]
    by_cases u : ∀ i, countVal z i = b i
    · rw [(monomialTensor_eq_one_iff _ _).mpr (iff.mpr u),(monomialTensor_eq_one_iff _ _).mpr u]
    · rw [(monomialTensor_eq_zero_iff _ _).mpr (mt iff.mp u),(monomialTensor_eq_zero_iff _ _).mpr u]
  · intro u j hj;apply Classical.byContradiction;intro nz
    exact hj ⟨p,mark u,fun z => nz (by dsimp only;rw [z,Field.mul_zero])⟩

end
end Mix
