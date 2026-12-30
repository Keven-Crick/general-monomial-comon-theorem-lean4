import Counts
import Cases
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

theorem nonvanishing (a : Hist n) (e : finSumNat n a = k) (ch : Field.CharZero F) :
    poly (monomialTensor (F:=F) (d:=k) a) a ≠ 0 := by
  rw [diagonal];simp only [↓reduceIte]
  apply ch
  have g := factorial a e
  have h := fact_pos k
  by_cases z : mult k a = 0
  · rw [z,Nat.zero_mul] at g;omega
  omega
theorem rational_head_one (b : Hist n) (p : ∀ i, 1 ≤ b i) :
    Exact (monomialTensor (F:=QRat) (d:=1+finSumNat n b) (consExp 1 b)) (prodTail b) :=
  close _ _ (by decide) (monomial_waring_ub_qrat b p)

def fourNodes (i : Fin 4) : GF5 := match i.val with
| 0 => GF5.z1
| 1 => GF5.z2
| 2 => GF5.z3
| _ => GF5.z4
theorem four_roots : Roots GF5 (fun _ : Fin 1 => 3) := by
  refine ⟨fun _ => fourNodes,?_,?_⟩
  · intro i j k ne
    have E : ∀ j k : Fin 4, j≠k → (fourNodes j = fourNodes k → False) := by
      intro a b g
      rcases a with ⟨v,p⟩;rcases b with ⟨w,q⟩
      match v,w with
      | 0,0 | 1,1 | 2,2 | 3,3 => exact absurd rfl g
      | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 =>
        exact fun e => GF5.noConfusion e
    exact E _ _ ne
  · intro i j
    change Field.pow (fourNodes j) 4 = 1
    rcases j with ⟨v,p⟩
    match v with
    | 0 => rfl
    | 1 => change Field.pow GF5.z2 4 = 1; decide +kernel
    | 2 => change Field.pow GF5.z3 4 = 1; decide +kernel
    | 3 => change Field.pow GF5.z4 4 = 1; decide +kernel

theorem three_three : Exact (monomialTensor (F:=GF5) (d:=6) (consExp 3 (fun _ : Fin 1 => 3))) 4 :=
  general_monomial_comon_equality 3 (fun _ : Fin 1 => 3) (by decide) (by decide) four_roots
theorem one_one_two_two_Q : Exact (monomialTensor (F:=QRat) (d:=6) Cases.D1122.p) 18 :=
  close 1 Cases.D1122.ts (by decide) Cases.D1122.rational
theorem one_one_two_two_five : Exact (monomialTensor (F:=GF5) (d:=6) Cases.D1122.p) 18 :=
  close 1 Cases.D1122.ts (by decide) Cases.D1122.five
theorem four_ones_two_Q : Exact (monomialTensor (F:=QRat) (d:=6) Cases.D11112.p) 24 :=
  close 1 Cases.D11112.ts (by decide) Cases.D11112.rational
theorem four_ones_two_five : Exact (monomialTensor (F:=GF5) (d:=6) Cases.D11112.p) 24 :=
  close 1 Cases.D11112.ts (by decide) Cases.D11112.five
theorem binary_trap : poly (D GF2 1 [1]) (consExp 1 (entries [1])) = 0 := by
  unfold D;rw [diagonal];simp only [↓reduceIte];rfl

end
end Mix
