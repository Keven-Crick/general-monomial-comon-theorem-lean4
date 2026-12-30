import MonomialRank.SliceRanks
import MonomialRank.Order6Branch2

/-!
# Exact Tensor Rank of `D_{1, 2, 3}` (`char ∉ {2, 3}`) & Rational Waring Rank Equality

Pure-`Init` Lean `4.37.0` proof resolving Comon's conjecture for the first
asymmetric order-6 monomial `D_{1, 2, 3}` (Waring rank `12`, cactus rank `6` — strictly `2×` cactus rank):
- **`monomial_123_rank_lb`:** Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
  `HasTensorRank (monomialTensor (d := 6) (exp3 1 2 3)) R → 12 ≤ R`.
- **`monomial_123_exact_rank_qrat`:** Over `QRat`,
  `R_{QRat}(D_{1, 2, 3}) = R^{sym}_{QRat}(D_{1, 2, 3}) = 12`.
-/

namespace MonomialRank

section Order6Main

variable {F : Type} [Field F]

/-- Elementary matrix bilinear form `E_{i0, j0}`. -/
private def matE (i0 j0 : Fin 3) : Fin 3 → Fin 3 → F :=
  fun i j => if i = i0 ∧ j = j0 then 1 else 0

/-- Two canonical annihilators of `D_{1,2,3}`: `A0 = E_{0,0}` and `A2 = E_{0,2} - E_{2,0}`. -/
private def annA0 : Fin 3 → Fin 3 → F := matE ⟨0, by omega⟩ ⟨0, by omega⟩

private def annA2 : Fin 3 → Fin 3 → F :=
  fun i j => matE ⟨0, by omega⟩ ⟨2, by omega⟩ i j - matE ⟨2, by omega⟩ ⟨0, by omega⟩ i j

/-- Bilinear pairing `⟨g, u ⊗ w⟩`. -/
private def pairB (g : Fin 3 → Fin 3 → F) (u w : Fin 3 → F) : F :=
  finSum 3 (fun i => finSum 3 (fun j => g i j * (u i * w j)))

private theorem pairB_matE (i0 j0 : Fin 3) (u w : Fin 3 → F) :
    pairB (matE i0 j0) u w = u i0 * w j0 := by
  unfold pairB matE
  have h1 : ∀ i : Fin 3, finSum 3 (fun j => (if i = i0 ∧ j = j0 then (1 : F) else 0) * (u i * w j)) =
      if i = i0 then u i * w j0 else 0 := fun i => by
    by_cases hi : i = i0
    · subst hi
      have h2 : ∀ j : Fin 3, (if i = i ∧ j = j0 then (1 : F) else 0) * (u i * w j) =
          if j = j0 then u i * w j else 0 := fun j => by
        by_cases hj : j = j0 <;> simp [hj, Field.one_mul, Field.zero_mul]
      rw [finSum_congr h2, finSum_ite_eq 3 j0 (fun j => u i * w j)]; simp
    · have h2 : ∀ j : Fin 3, (if i = i0 ∧ j = j0 then (1 : F) else 0) * (u i * w j) = 0 := fun j => by
        simp [hi, Field.zero_mul]
      rw [finSum_congr h2, finSum_const_zero]; simp [hi]
  rw [finSum_congr h1, finSum_ite_eq 3 i0 (fun i => u i * w j0)]

private theorem pairB_annA2 (u w : Fin 3 → F) :
    pairB annA2 u w = u ⟨0, by omega⟩ * w ⟨2, by omega⟩ - u ⟨2, by omega⟩ * w ⟨0, by omega⟩ := by
  unfold pairB annA2
  have h1 : ∀ i : Fin 3,
      finSum 3 (fun j => (matE ⟨0, by omega⟩ ⟨2, by omega⟩ i j - matE ⟨2, by omega⟩ ⟨0, by omega⟩ i j) * (u i * w j)) =
      finSum 3 (fun j => matE ⟨0, by omega⟩ ⟨2, by omega⟩ i j * (u i * w j)) -
      finSum 3 (fun j => matE ⟨2, by omega⟩ ⟨0, by omega⟩ i j * (u i * w j)) := fun i => by
    rw [← finSum_sub]; apply finSum_congr; intro j; rw [Field.sub_mul]
  rw [finSum_congr h1, finSum_sub]
  exact congrArg (fun x => x - pairB (matE ⟨2, by omega⟩ ⟨0, by omega⟩) u w) (pairB_matE _ _ u w) |>.trans
    (by rw [pairB_matE])

/-- Six basis bilinear forms parameterized by an annihilator `Astar`. -/
private def basis6 (Astar : Fin 3 → Fin 3 → F) (a : Fin 6) : Fin 3 → Fin 3 → F :=
  match a.val with
  | 0 => Astar
  | 1 => matE ⟨0, by omega⟩ ⟨1, by omega⟩
  | 2 => matE ⟨0, by omega⟩ ⟨2, by omega⟩
  | 3 => matE ⟨1, by omega⟩ ⟨1, by omega⟩
  | 4 => matE ⟨1, by omega⟩ ⟨2, by omega⟩
  | _ => matE ⟨2, by omega⟩ ⟨2, by omega⟩

private def gOf6 (Astar : Fin 3 → Fin 3 → F) (c : Fin 6 → F) : Fin 3 → Fin 3 → F :=
  fun i j => finSum 6 (fun a => c a * basis6 Astar a i j)

private theorem pairB_gOf6 (Astar : Fin 3 → Fin 3 → F) (c : Fin 6 → F) (u w : Fin 3 → F) :
    pairB (gOf6 Astar c) u w = dotF c (fun a => pairB (basis6 Astar a) u w) := by
  unfold pairB gOf6 dotF
  have h1 : ∀ i : Fin 3,
      finSum 3 (fun j => finSum 6 (fun a => c a * basis6 Astar a i j) * (u i * w j)) =
      finSum 6 (fun a => finSum 3 (fun j => c a * (basis6 Astar a i j * (u i * w j)))) := fun i => by
    have hi : ∀ j : Fin 3,
        finSum 6 (fun a => c a * basis6 Astar a i j) * (u i * w j) =
        finSum 6 (fun a => c a * (basis6 Astar a i j * (u i * w j))) := fun j => by
      rw [← finSum_mul_right]; apply finSum_congr; intro a; rw [Field.mul_assoc]
    rw [finSum_congr hi, finSum_swap]
  rw [finSum_congr h1, finSum_swap]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]; apply finSum_congr; intro i; rw [← finSum_mul_left]

private theorem contract01_gOf6_D123 {Astar : Fin 3 → Fin 3 → F}
    (hAnn : Astar = annA0 ∨ Astar = annA2) (c : Fin 6 → F) :
    contract01 (gOf6 Astar c) (monomialTensor (F := F) (d := 6) (exp3 1 2 3)) =
    slice123 (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) := by
  rw [contract01_D123]
  have h01 : gOf6 Astar c ⟨0, by omega⟩ ⟨1, by omega⟩ + gOf6 Astar c ⟨1, by omega⟩ ⟨0, by omega⟩ = c ⟨1, by omega⟩ := by
    unfold gOf6; rw [finSum_6, finSum_6]
    rcases hAnn with rfl | rfl <;>
      simp [basis6, annA0, annA2, matE, Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero, Field.sub_self]
  have h02 : gOf6 Astar c ⟨0, by omega⟩ ⟨2, by omega⟩ + gOf6 Astar c ⟨2, by omega⟩ ⟨0, by omega⟩ = c ⟨2, by omega⟩ := by
    unfold gOf6; rw [finSum_6, finSum_6]
    rcases hAnn with rfl | rfl
    · simp [basis6, annA0, matE, Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero]
    · simp only [basis6, annA2, matE, Fin.mk.injEq, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
                 Field.sub_zero, Field.zero_sub, Field.mul_one, Field.mul_zero, Field.mul_neg,
                 Field.add_zero]
      rw [show c ⟨0, by omega⟩ + c ⟨2, by omega⟩ + -(c ⟨0, by omega⟩) =
               (c ⟨0, by omega⟩ + -(c ⟨0, by omega⟩)) + c ⟨2, by omega⟩ by ac_rfl,
          Field.add_neg_cancel, Field.zero_add]
  have h11 : gOf6 Astar c ⟨1, by omega⟩ ⟨1, by omega⟩ = c ⟨3, by omega⟩ := by
    unfold gOf6; rw [finSum_6]
    rcases hAnn with rfl | rfl <;>
      simp [basis6, annA0, annA2, matE, Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero, Field.sub_self]
  have h12 : gOf6 Astar c ⟨1, by omega⟩ ⟨2, by omega⟩ + gOf6 Astar c ⟨2, by omega⟩ ⟨1, by omega⟩ = c ⟨4, by omega⟩ := by
    unfold gOf6; rw [finSum_6, finSum_6]
    rcases hAnn with rfl | rfl <;>
      simp [basis6, annA0, annA2, matE, Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero, Field.sub_self]
  have h22 : gOf6 Astar c ⟨2, by omega⟩ ⟨2, by omega⟩ = c ⟨5, by omega⟩ := by
    unfold gOf6; rw [finSum_6]
    rcases hAnn with rfl | rfl <;>
      simp [basis6, annA0, annA2, matE, Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero, Field.sub_self]
  rw [h01, h02, h11, h12, h22]

/-- **Exact Tensor Rank Lower Bound for `D_{1, 2, 3}` (`monomial_123_rank_lb`):**
Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
`HasTensorRank (monomialTensor (d := 6) (exp3 1 2 3)) R → 12 ≤ R`. -/
theorem monomial_123_rank_lb (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {R : Nat} (hR : HasTensorRank (monomialTensor (F := F) (d := 6) (exp3 1 2 3)) R) :
    12 ≤ R := by
  apply Classical.byContradiction; intro hlt
  have h11 : HasTensorRank (monomialTensor (F := F) (d := 6) (exp3 1 2 3)) 11 :=
    hasTensorRank_mono hR (by omega)
  obtain ⟨v, hT⟩ := h11
  -- Step 1: Select `Astar ∈ {annA0, annA2}` nonzero on `≥ 2` terms `r : Fin 11`!
  have hex_Astar : ∃ Astar : Fin 3 → Fin 3 → F,
      (Astar = annA0 ∨ Astar = annA2) ∧
      cardFin 11 (fun r => pairB Astar (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) ≤ 9 := by
    have hE02_con : contract01 (matE ⟨0, by omega⟩ ⟨2, by omega⟩) (monomialTensor (F := F) (d := 6) (exp3 1 2 3)) =
                    slice123 0 1 0 0 0 := by
      rw [contract01_D123]; simp [matE, Field.add_zero]
    have hE02_cap : cardFin 11 (fun r => pairB (matE ⟨0, by omega⟩ ⟨2, by omega⟩) (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) + 3 ≤ 11 :=
      contract01_hyperplane_cap (d := 3) v hT (matE ⟨0, by omega⟩ ⟨2, by omega⟩)
        (fun _ hr => by rw [hE02_con] at hr; exact slice123_rank_ge_3_c2 Field.one_ne_zero hr)
    have hE02_nz : 3 ≤ cardFin 11 (fun r => v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0) := by
      have hiff : ∀ r : Fin 11,
          (pairB (matE ⟨0, by omega⟩ ⟨2, by omega⟩) (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) ↔
          (v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨2, by omega⟩ = 0) := fun r => by
        rw [pairB_matE]
      rw [cardFin_congr hiff] at hE02_cap
      have hcompl : cardFin 11 (fun r => v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨2, by omega⟩ = 0) +
                    cardFin 11 (fun r => v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0) = 11 :=
        cardFin_add_compl 11 _
      omega
    have hcov : ∀ r : Fin 11,
        v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 0 →
        pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0 ∨
        pairB annA2 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0 := by
      intro r h02
      by_cases ha0 : pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0
      · exact Or.inl ha0
      · right
        have ha0z : v r ⟨0, by omega⟩ ⟨0, by omega⟩ * v r ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
          have hz := Classical.byContradiction ha0
          unfold annA0 at hz; rw [pairB_matE] at hz; exact hz
        have hv00 : v r ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := fun h => h02 (by rw [h, Field.zero_mul])
        have hv10 : v r ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 :=
          Field.mul_left_cancel hv00 (by rw [Field.mul_zero]; exact ha0z)
        rw [pairB_annA2, hv10, Field.mul_zero, Field.sub_zero]
        exact h02
    have hmono := cardFin_mono hcov
    have hor := cardFin_or_le 11
      (fun r => pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0)
      (fun r => pairB annA2 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0)
    by_cases hA0 : 2 ≤ cardFin 11 (fun r => pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0)
    · have hc : cardFin 11 (fun r => pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) +
                cardFin 11 (fun r => pairB annA0 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0) = 11 :=
        cardFin_add_compl 11 _
      exact ⟨annA0, Or.inl rfl, by omega⟩
    · have hA2 : 2 ≤ cardFin 11 (fun r => pairB annA2 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0) := by omega
      have hc : cardFin 11 (fun r => pairB annA2 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) +
                cardFin 11 (fun r => pairB annA2 (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) ≠ 0) = 11 :=
        cardFin_add_compl 11 _
      exact ⟨annA2, Or.inr rfl, by omega⟩
  obtain ⟨Astar, hAnn, hAstar_le9⟩ := hex_Astar
  -- Step 2: Build the 11 points `p : Fin 11 → Fin 6 → F` and verify `Caps123 F p`!
  let p : Fin 11 → Fin 6 → F := fun r a => pairB (basis6 Astar a) (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩)
  have hcap_gen : ∀ (c : Fin 6 → F) (m : Nat),
      (∀ r', HasTensorRank (slice123 (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩)) r' → m ≤ r') →
      cardFin 11 (fun r => dotF c (p r) = 0) + m ≤ 11 := by
    intro c m hlb
    have hcon := contract01_gOf6_D123 hAnn c
    have hcap := contract01_hyperplane_cap (d := 3) v hT (gOf6 Astar c) (by rw [hcon]; exact hlb)
    have hiff : ∀ r : Fin 11,
        (finSum 3 (fun i => finSum 3 (fun j => gOf6 Astar c i j * (v r ⟨0, by omega⟩ i * v r ⟨1, by omega⟩ j))) = 0) ↔
        (dotF c (p r) = 0) := fun r => by
      change (pairB (gOf6 Astar c) (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) ↔ (dotF c (p r) = 0)
      rw [pairB_gOf6]
    rw [cardFin_congr hiff] at hcap; exact hcap
  have hcap6 : ∀ c : Fin 6 → F, (c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0) →
      cardFin 11 (fun r => dotF c (p r) = 0) ≤ 5 := fun c h => by
    have := hcap_gen c 6 (fun _ hr => slice123_rank_ge_6 h hr); omega
  have hcap4_c3 : ∀ c : Fin 6 → F, c ⟨3, by omega⟩ ≠ 0 →
      cardFin 11 (fun r => dotF c (p r) = 0) ≤ 7 := fun c hc3 => by
    by_cases h45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0
    · exact Nat.le_trans (hcap6 c h45) (by omega)
    · have hc4 : c ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inl h))
      have hc5 : c ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inr h))
      have := hcap_gen c 4 (fun _ hr => by rw [hc4, hc5] at hr; exact slice123_rank_ge_4_c3 hc3 hr)
      omega
  have hcap4_c1 : ∀ c : Fin 6 → F, c ⟨2, by omega⟩ = 0 → c ⟨1, by omega⟩ ≠ 0 →
      cardFin 11 (fun r => dotF c (p r) = 0) ≤ 7 := fun c hc2 hc1 => by
    by_cases h45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0
    · exact Nat.le_trans (hcap6 c h45) (by omega)
    · by_cases hc3 : c ⟨3, by omega⟩ ≠ 0
      · exact hcap4_c3 c hc3
      · have hc30 : c ⟨3, by omega⟩ = 0 := Classical.byContradiction hc3
        have hc4 : c ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inl h))
        have hc5 : c ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inr h))
        have := hcap_gen c 4 (fun _ hr => by rw [hc2, hc30, hc4, hc5] at hr; exact slice123_rank_ge_4_c1 hc1 hr)
        omega
  have hcap3_c2 : ∀ c : Fin 6 → F, c ⟨2, by omega⟩ ≠ 0 →
      cardFin 11 (fun r => dotF c (p r) = 0) ≤ 8 := fun c hc2 => by
    by_cases h45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0
    · exact Nat.le_trans (hcap6 c h45) (by omega)
    · by_cases hc3 : c ⟨3, by omega⟩ ≠ 0
      · exact Nat.le_trans (hcap4_c3 c hc3) (by omega)
      · have hc30 : c ⟨3, by omega⟩ = 0 := Classical.byContradiction hc3
        have hc4 : c ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inl h))
        have hc5 : c ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inr h))
        have := hcap_gen c 3 (fun _ hr => by rw [hc30, hc4, hc5] at hr; exact slice123_rank_ge_3_c2 hc2 hr)
        omega
  have C : Caps123 F p := {
    cap7 := fun c hc5 hQ => by
      have hQ' : Q123 (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) ≠ 0 := hQ
      have := hcap_gen c 7 (fun _ hr => slice123_rank_ge_7 hc5 hQ' hr); omega
    cap6 := hcap6
    cap5 := fun c hc2 hc3 => by
      by_cases h45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0
      · exact Nat.le_trans (hcap6 c h45) (by omega)
      · have hc4 : c ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inl h))
        have hc5 : c ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => h45 (Or.inr h))
        have := hcap_gen c 5 (fun _ hr => by rw [hc4, hc5] at hr; exact slice123_rank_ge_5 hc2 hc3 hr)
        omega
    cap4_c3 := hcap4_c3
    cap4_c1 := hcap4_c1
    cap3_c2 := hcap3_c2
    capAny := fun c ⟨a, ha⟩ => by
      by_cases hna : isNonAnn c
      · by_cases hc2 : c ⟨2, by omega⟩ ≠ 0
        · exact Nat.le_trans (hcap3_c2 c hc2) (by omega)
        · have hc20 : c ⟨2, by omega⟩ = 0 := Classical.byContradiction hc2
          rcases hna with h1 | h2' | h3' | h4 | h5
          · exact Nat.le_trans (hcap4_c1 c hc20 h1) (by omega)
          · exact absurd h2' hc2
          · exact Nat.le_trans (hcap4_c3 c h3') (by omega)
          · exact Nat.le_trans (hcap6 c (Or.inl h4)) (by omega)
          · exact Nat.le_trans (hcap6 c (Or.inr h5)) (by omega)
      · have h1 : c ⟨1, by omega⟩ = 0 := Classical.byContradiction (fun h => hna (Or.inl h))
        have h2' : c ⟨2, by omega⟩ = 0 := Classical.byContradiction (fun h => hna (Or.inr (Or.inl h)))
        have h3' : c ⟨3, by omega⟩ = 0 := Classical.byContradiction (fun h => hna (Or.inr (Or.inr (Or.inl h))))
        have h4 : c ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => hna (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have h5 : c ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => hna (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        have h0 : c ⟨0, by omega⟩ ≠ 0 := by
          rcases a with ⟨av, _⟩; match av with
          | 0 => exact ha
          | 1 => exact absurd h1 ha | 2 => exact absurd h2' ha | 3 => exact absurd h3' ha
          | 4 => exact absurd h4 ha | 5 => exact absurd h5 ha
        have hiff : ∀ r : Fin 11, (dotF c (p r) = 0) ↔
            (pairB Astar (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) := fun r => by
          unfold dotF; rw [finSum_6, h1, h2', h3', h4, h5]
          simp only [Field.zero_mul, Field.add_zero]
          change (c ⟨0, by omega⟩ * pairB Astar (v r ⟨0, by omega⟩) (v r ⟨1, by omega⟩) = 0) ↔ _
          constructor
          · intro hz; exact Field.mul_left_cancel h0 (by rw [Field.mul_zero]; exact hz)
          · intro hz; rw [hz, Field.mul_zero]
        rw [cardFin_congr hiff]; exact hAstar_le9
  }
  -- Step 3: Split into Branch 1 vs Branch 2!
  by_cases hB2 : ∃ c0 : Fin 6 → F, isNonAnn c0 ∧ 7 ≤ cardFin 11 (fun r => dotF c0 (p r) = 0)
  · exact d123_branch2_contra h2 h3 C hB2
  · exact d123_branch1_contra h2 h3 C (fun c hc => Classical.byContradiction (fun hgt => hB2 ⟨c, hc, by omega⟩))

/-- **Exact Rational Tensor & Waring Rank of `D_{1, 2, 3}` (`monomial_123_exact_rank_qrat`):**
Over `QRat`, `R_{QRat}(D_{1, 2, 3}) = R^{sym}_{QRat}(D_{1, 2, 3}) = 12`
(strictly `2×` cactus rank `6`, resolving Comon's conjecture for the first asymmetric order-6 monomial). -/
theorem monomial_123_exact_rank_qrat :
    HasSymRank (monomialTensor (F := QRat) (d := 6) (exp3 1 2 3)) 12 ∧
    ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 6) (exp3 1 2 3)) R → 12 ≤ R := by
  have hub := monomial_waring_ub_qrat (k := 2) (exp2 2 3) (fun i => by
    rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp [exp2])
  have hprod : finProdNat 2 (fun i : Fin 2 => exp2 2 3 i + 1) = 12 := by simp [finProdNat, exp2]
  have hd : 1 + finSumNat 2 (exp2 2 3) = 6 := by simp [finSumNat, exp2]
  have he : consExp 1 (exp2 2 3) = exp3 1 2 3 := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp [consExp, exp2, exp3]
  rw [hprod, he] at hub
  have hub6 : HasSymRank (monomialTensor (F := QRat) (d := 6) (exp3 1 2 3)) 12 := by
    rw [hd] at hub; exact hub
  exact ⟨hub6, fun _ hR =>
    monomial_123_rank_lb (QRat.charZero 2 (by omega)) (QRat.charZero 3 (by omega)) hR⟩

end Order6Main

end MonomialRank
