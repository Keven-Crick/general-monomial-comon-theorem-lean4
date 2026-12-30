import Six
open MonomialRank
namespace Cases
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 8000
private def gf5Z2 : Fin 2 → GF5
  | ⟨0, _⟩ => GF5.z1 | ⟨1, _⟩ => GF5.z4

/-- Zero-sum distinct tuple in `GF5` of length `3` (`{0, 1, 4}`, `0 + 1 + 4 = 0 mod 5`). -/
private def gf5Z3 : Fin 3 → GF5
  | ⟨0, _⟩ => GF5.z0 | ⟨1, _⟩ => GF5.z1 | ⟨2, _⟩ => GF5.z4

/-- Zero-sum distinct tuple in `GF5` of length `4` (`{1, 2, 3, 4}`, `1 + 2 + 3 + 4 = 0 mod 5`). -/
private def gf5Z4 : Fin 4 → GF5
  | ⟨0, _⟩ => GF5.z1 | ⟨1, _⟩ => GF5.z2 | ⟨2, _⟩ => GF5.z3 | ⟨3, _⟩ => GF5.z4

private theorem gf5Z2_inj : ∀ i j : Fin 2, i ≠ j → gf5Z2 i ≠ gf5Z2 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 | 1, 0 => exact fun h => GF5.noConfusion h

private theorem gf5Z2_sum : finSum 2 gf5Z2 = 0 := rfl

private theorem gf5Z3_inj : ∀ i j : Fin 3, i ≠ j → gf5Z3 i ≠ gf5Z3 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => exact fun h => GF5.noConfusion h

private theorem gf5Z3_sum : finSum 3 gf5Z3 = 0 := rfl

private theorem gf5Z4_inj : ∀ i j : Fin 4, i ≠ j → gf5Z4 i ≠ gf5Z4 j := by
  intro i j hij; rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => exact fun h => GF5.noConfusion h

private theorem gf5Z4_sum : finSum 4 gf5Z4 = 0 := rfl

namespace D1122
def ts : Fin 3 → Nat := fun i => if i.val=0 then 1 else if i.val=1 then 2 else 2
def p := consExp 1 ts
def a : Fin 4 → Fin 4 := fun i => if i.val=0 then 1 else if i.val=1 then 0 else if i.val=2 then 0 else 0
def b : Fin 4 → Fin 4 := fun i => if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 1 else 1
def C : Fin 4 → Split.Word 4 := fun i => if i.val=0 then Split.w 2 3 3 else if i.val=1 then Split.w 2 3 3 else if i.val=2 then Split.w 2 3 3 else Split.w 2 2 3
def U : Fin 10 → Split.Word 4 := fun i => if i.val=0 then Split.w 0 1 2 else if i.val=1 then Split.w 0 1 3 else if i.val=2 then Split.w 0 2 2 else if i.val=3 then Split.w 0 2 3 else if i.val=4 then Split.w 0 3 3 else if i.val=5 then Split.w 1 2 2 else if i.val=6 then Split.w 1 2 3 else if i.val=7 then Split.w 1 3 3 else if i.val=8 then Split.w 2 2 3 else Split.w 2 3 3
def V : Fin 10 → Split.Word 4 := fun i => if i.val=0 then Split.w 2 3 3 else if i.val=1 then Split.w 2 2 3 else if i.val=2 then Split.w 1 3 3 else if i.val=3 then Split.w 1 2 3 else if i.val=4 then Split.w 1 2 2 else if i.val=5 then Split.w 0 3 3 else if i.val=6 then Split.w 0 2 3 else if i.val=7 then Split.w 0 2 2 else if i.val=8 then Split.w 0 1 3 else Split.w 0 1 2
theorem rank {F : Type} [Field F] {r : Nat}
    (h : HasTensorRank (monomialTensor (F:=F) (d:=6) p) r) : 18 ≤ r :=
  Split.six p a b C U V (by decide +kernel) (by decide +kernel) h
theorem rational : HasSymRank (monomialTensor (F:=QRat) (d:=6) p) 18 :=
  monomial_waring_ub_qrat ts (by decide +kernel)
theorem five : HasSymRank (monomialTensor (F:=GF5) (d:=6) p) 18 :=
  monomial_waring_ub_zero_sum ts
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2 | 1 => exact gf5Z3 | 2 => exact gf5Z3)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_inj | 1 => exact gf5Z3_inj | 2 => exact gf5Z3_inj)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_sum | 1 => exact gf5Z3_sum | 2 => exact gf5Z3_sum)
end D1122

namespace D11112
def ts : Fin 4 → Nat := fun i => if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else 2
def p := consExp 1 ts
def a : Fin 5 → Fin 5 := fun i => if i.val=0 then 1 else if i.val=1 then 0 else if i.val=2 then 0 else if i.val=3 then 0 else 0
def b : Fin 5 → Fin 5 := fun i => if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 1 else if i.val=3 then 1 else 1
def C : Fin 5 → Split.Word 5 := fun i => if i.val=0 then Split.w 3 4 4 else if i.val=1 then Split.w 3 4 4 else if i.val=2 then Split.w 3 4 4 else if i.val=3 then Split.w 2 4 4 else Split.w 2 3 4
def U : Fin 14 → Split.Word 5 := fun i => if i.val=0 then Split.w 0 1 2 else if i.val=1 then Split.w 0 1 3 else if i.val=2 then Split.w 0 1 4 else if i.val=3 then Split.w 0 2 3 else if i.val=4 then Split.w 0 2 4 else if i.val=5 then Split.w 0 3 4 else if i.val=6 then Split.w 0 4 4 else if i.val=7 then Split.w 1 2 3 else if i.val=8 then Split.w 1 2 4 else if i.val=9 then Split.w 1 3 4 else if i.val=10 then Split.w 1 4 4 else if i.val=11 then Split.w 2 3 4 else if i.val=12 then Split.w 2 4 4 else Split.w 3 4 4
def V : Fin 14 → Split.Word 5 := fun i => if i.val=0 then Split.w 3 4 4 else if i.val=1 then Split.w 2 4 4 else if i.val=2 then Split.w 2 3 4 else if i.val=3 then Split.w 1 4 4 else if i.val=4 then Split.w 1 3 4 else if i.val=5 then Split.w 1 2 4 else if i.val=6 then Split.w 1 2 3 else if i.val=7 then Split.w 0 4 4 else if i.val=8 then Split.w 0 3 4 else if i.val=9 then Split.w 0 2 4 else if i.val=10 then Split.w 0 2 3 else if i.val=11 then Split.w 0 1 4 else if i.val=12 then Split.w 0 1 3 else Split.w 0 1 2
theorem rank {F : Type} [Field F] {r : Nat}
    (h : HasTensorRank (monomialTensor (F:=F) (d:=6) p) r) : 24 ≤ r :=
  Split.six p a b C U V (by decide +kernel) (by decide +kernel) h
theorem rational : HasSymRank (monomialTensor (F:=QRat) (d:=6) p) 24 :=
  monomial_waring_ub_qrat ts (by decide +kernel)
theorem five : HasSymRank (monomialTensor (F:=GF5) (d:=6) p) 24 :=
  monomial_waring_ub_zero_sum ts
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2 | 1 => exact gf5Z2 | 2 => exact gf5Z2 | 3 => exact gf5Z3)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_inj | 1 => exact gf5Z2_inj | 2 => exact gf5Z2_inj | 3 => exact gf5Z3_inj)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_sum | 1 => exact gf5Z2_sum | 2 => exact gf5Z2_sum | 3 => exact gf5Z3_sum)
end D11112

namespace D1113
def ts : Fin 3 → Nat := fun i => if i.val=0 then 1 else if i.val=1 then 1 else 3
def p := consExp 1 ts
def a : Fin 4 → Fin 4 := fun i => if i.val=0 then 1 else if i.val=1 then 0 else if i.val=2 then 0 else 0
def b : Fin 4 → Fin 4 := fun i => if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 1 else 1
def C : Fin 4 → Split.Word 4 := fun i => if i.val=0 then Split.w 3 3 3 else if i.val=1 then Split.w 3 3 3 else if i.val=2 then Split.w 3 3 3 else Split.w 2 3 3
def U : Fin 8 → Split.Word 4 := fun i => if i.val=0 then Split.w 0 1 2 else if i.val=1 then Split.w 0 1 3 else if i.val=2 then Split.w 0 2 3 else if i.val=3 then Split.w 0 3 3 else if i.val=4 then Split.w 1 2 3 else if i.val=5 then Split.w 1 3 3 else if i.val=6 then Split.w 2 3 3 else Split.w 3 3 3
def V : Fin 8 → Split.Word 4 := fun i => if i.val=0 then Split.w 3 3 3 else if i.val=1 then Split.w 2 3 3 else if i.val=2 then Split.w 1 3 3 else if i.val=3 then Split.w 1 2 3 else if i.val=4 then Split.w 0 3 3 else if i.val=5 then Split.w 0 2 3 else if i.val=6 then Split.w 0 1 3 else Split.w 0 1 2
theorem rank {F : Type} [Field F] {r : Nat}
    (h : HasTensorRank (monomialTensor (F:=F) (d:=6) p) r) : 16 ≤ r :=
  Split.six p a b C U V (by decide +kernel) (by decide +kernel) h
theorem rational : HasSymRank (monomialTensor (F:=QRat) (d:=6) p) 16 :=
  monomial_waring_ub_qrat ts (by decide +kernel)
theorem five : HasSymRank (monomialTensor (F:=GF5) (d:=6) p) 16 :=
  monomial_waring_ub_zero_sum ts
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2 | 1 => exact gf5Z2 | 2 => exact gf5Z4)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_inj | 1 => exact gf5Z2_inj | 2 => exact gf5Z4_inj)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_sum | 1 => exact gf5Z2_sum | 2 => exact gf5Z4_sum)
end D1113

namespace D111111
def ts : Fin 5 → Nat := fun i => if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else 1
def p := consExp 1 ts
def a : Fin 6 → Fin 6 := fun i => if i.val=0 then 1 else if i.val=1 then 0 else if i.val=2 then 0 else if i.val=3 then 0 else if i.val=4 then 0 else 0
def b : Fin 6 → Fin 6 := fun i => if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def C : Fin 6 → Split.Word 6 := fun i => if i.val=0 then Split.w 3 4 5 else if i.val=1 then Split.w 3 4 5 else if i.val=2 then Split.w 3 4 5 else if i.val=3 then Split.w 2 4 5 else if i.val=4 then Split.w 2 3 5 else Split.w 2 3 4
def U : Fin 20 → Split.Word 6 := fun i => if i.val=0 then Split.w 0 1 2 else if i.val=1 then Split.w 0 1 3 else if i.val=2 then Split.w 0 1 4 else if i.val=3 then Split.w 0 1 5 else if i.val=4 then Split.w 0 2 3 else if i.val=5 then Split.w 0 2 4 else if i.val=6 then Split.w 0 2 5 else if i.val=7 then Split.w 0 3 4 else if i.val=8 then Split.w 0 3 5 else if i.val=9 then Split.w 0 4 5 else if i.val=10 then Split.w 1 2 3 else if i.val=11 then Split.w 1 2 4 else if i.val=12 then Split.w 1 2 5 else if i.val=13 then Split.w 1 3 4 else if i.val=14 then Split.w 1 3 5 else if i.val=15 then Split.w 1 4 5 else if i.val=16 then Split.w 2 3 4 else if i.val=17 then Split.w 2 3 5 else if i.val=18 then Split.w 2 4 5 else Split.w 3 4 5
def V : Fin 20 → Split.Word 6 := fun i => if i.val=0 then Split.w 3 4 5 else if i.val=1 then Split.w 2 4 5 else if i.val=2 then Split.w 2 3 5 else if i.val=3 then Split.w 2 3 4 else if i.val=4 then Split.w 1 4 5 else if i.val=5 then Split.w 1 3 5 else if i.val=6 then Split.w 1 3 4 else if i.val=7 then Split.w 1 2 5 else if i.val=8 then Split.w 1 2 4 else if i.val=9 then Split.w 1 2 3 else if i.val=10 then Split.w 0 4 5 else if i.val=11 then Split.w 0 3 5 else if i.val=12 then Split.w 0 3 4 else if i.val=13 then Split.w 0 2 5 else if i.val=14 then Split.w 0 2 4 else if i.val=15 then Split.w 0 2 3 else if i.val=16 then Split.w 0 1 5 else if i.val=17 then Split.w 0 1 4 else if i.val=18 then Split.w 0 1 3 else Split.w 0 1 2
theorem rank {F : Type} [Field F] {r : Nat}
    (h : HasTensorRank (monomialTensor (F:=F) (d:=6) p) r) : 32 ≤ r :=
  Split.six p a b C U V (by decide +kernel) (by decide +kernel) h
theorem rational : HasSymRank (monomialTensor (F:=QRat) (d:=6) p) 32 :=
  monomial_waring_ub_qrat ts (by decide +kernel)
theorem five : HasSymRank (monomialTensor (F:=GF5) (d:=6) p) 32 :=
  monomial_waring_ub_zero_sum ts
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2 | 1 => exact gf5Z2 | 2 => exact gf5Z2 | 3 => exact gf5Z2 | 4 => exact gf5Z2)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_inj | 1 => exact gf5Z2_inj | 2 => exact gf5Z2_inj | 3 => exact gf5Z2_inj | 4 => exact gf5Z2_inj)
    (fun i => by rcases i with ⟨iv,_⟩; match iv with | 0 => exact gf5Z2_sum | 1 => exact gf5Z2_sum | 2 => exact gf5Z2_sum | 3 => exact gf5Z2_sum | 4 => exact gf5Z2_sum)
end D111111
end
end Cases
