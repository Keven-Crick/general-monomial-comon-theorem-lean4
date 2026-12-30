import MonomialRank.SliceRanks
import MonomialRank.LinAlgExtras

/-!
# Exact Tensor Rank of All Remaining Asymmetric Order-5 Monomials (`D_{1,2,2}` & `D_{1,1,1,2}`)

Pure-`Init` Lean `4.37.0` proofs for `MonomialRank`:
1. **`monomial_122_rank_lb`:** Over EVERY field `F` with `char ≠ 3` (including `GF2`, `GF5`, `QRat`),
   `HasTensorRank D_{1, 2, 2} R → 9 ≤ R`.
   Corollary `monomial_122_exact_rank_qrat`: `R_{QRat}(D_{1, 2, 2}) = R^{sym}_{QRat}(D_{1, 2, 2}) = 9`.
2. **`monomial_1112_rank_lb`:** Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
   `HasTensorRank D_{1, 1, 1, 2} R → 12 ≤ R`.
   Corollary `monomial_1112_exact_rank_qrat`: `R_{QRat}(D_{1, 1, 1, 2}) = R^{sym}_{QRat}(D_{1, 1, 1, 2}) = 12`.
-/

namespace MonomialRank

/-! ## 1. Exact Tensor Rank of `D_{1, 2, 2}` (`char ≠ 3`, including `GF2`) -/

section Monomial122

variable {F : Type} [Field F]

/-- **Exact Tensor Rank Lower Bound for `D_{1, 2, 2}` (`monomial_122_rank_lb`):**
Over EVERY field `F` with `char ≠ 3` (including `GF2`, `GF5`, `QRat`),
`HasTensorRank D_{1, 2, 2} R → 9 ≤ R`. -/
theorem monomial_122_rank_lb (h3 : Field.ofNat (F := F) 3 ≠ 0) {R : Nat}
    (hR : HasTensorRank (monomialTensor (F := F) (d := 5) (exp3 1 2 2)) R) :
    9 ≤ R := by
  apply Classical.byContradiction; intro hlt
  have h8 : HasTensorRank (monomialTensor (F := F) (d := 5) (exp3 1 2 2)) 8 :=
    hasTensorRank_mono hR (by omega)
  obtain ⟨v, hT⟩ := h8
  let x : Fin 8 → F := fun r => v r ⟨0, by omega⟩ ⟨0, by omega⟩
  let y : Fin 8 → F := fun r => v r ⟨0, by omega⟩ ⟨1, by omega⟩
  let z : Fin 8 → F := fun r => v r ⟨0, by omega⟩ ⟨2, by omega⟩
  let lin : F → F → F → Fin 8 → F := fun c0 c1 c2 r => c0 * x r + c1 * y r + c2 * z r
  -- Helper: connect `lin c0 c1 c2 r` to `finSum 3 (fun j => f j * v r 0 j)`
  have hcap_gen : ∀ (c0 c1 c2 : F) (m : Nat),
      (∀ r', HasTensorRank (slice122 c0 c1 c2) r' → m ≤ r') →
      cardFin 8 (fun r => lin c0 c1 c2 r = 0) + m ≤ 8 := by
    intro c0 c1 c2 m hlb
    let f : Fin 3 → F := fun j => if j.val = 0 then c0 else if j.val = 1 then c1 else c2
    have hcon : contract0 f (monomialTensor (F := F) (d := 5) (exp3 1 2 2)) = slice122 c0 c1 c2 := by
      rw [contract0_D122]; rfl
    have hc := contract0_hyperplane_cap (d := 3) v hT f (by rw [hcon]; exact hlb)
    have heq : ∀ r : Fin 8,
        (finSum 3 (fun j => f j * v r ⟨0, by omega⟩ j) = 0) ↔ (lin c0 c1 c2 r = 0) := by
      intro r; rw [finSum_3]; rfl
    rw [cardFin_congr heq] at hc
    exact hc
  have hcap7 : ∀ {c0 c1 c2 : F}, c0 ≠ 0 → c1 ≠ 0 → c2 ≠ 0 →
      cardFin 8 (fun r => lin c0 c1 c2 r = 0) ≤ 1 := by
    intro c0 c1 c2 hc0 hc1 hc2
    have h := hcap_gen c0 c1 c2 7 (fun _ hr => slice122_rank_ge_7 h3 hc0 hc1 hc2 hr)
    omega
  have hcap6 : ∀ {c0 c1 c2 : F}, (c1 ≠ 0 ∨ c2 ≠ 0) →
      cardFin 8 (fun r => lin c0 c1 c2 r = 0) ≤ 2 := by
    intro c0 c1 c2 h
    have h' := hcap_gen c0 c1 c2 6 (fun _ hr => slice122_rank_ge_6 h hr)
    omega
  have hcap3 : ∀ {c0 : F}, c0 ≠ 0 →
      cardFin 8 (fun r => lin c0 0 0 r = 0) ≤ 5 := by
    intro c0 hc0
    have h' := hcap_gen c0 0 0 3 (fun _ hr => slice122_rank_ge_3 hc0 hr)
    omega
  -- Two-point cross-product kill rule: if `r1 ≠ r2` both satisfy `lin c0 c1 c2 = 0`, then `c0=0 ∨ c1=0 ∨ c2=0`!
  have htwo_kill : ∀ {c0 c1 c2 : F} {r1 r2 : Fin 8}, r1 ≠ r2 →
      lin c0 c1 c2 r1 = 0 → lin c0 c1 c2 r2 = 0 → c0 = 0 ∨ c1 = 0 ∨ c2 = 0 := by
    intro c0 c1 c2 r1 r2 hne h1 h2
    apply Classical.byContradiction; intro hnone
    have hc0 : c0 ≠ 0 := fun h => hnone (Or.inl h)
    have hc1 : c1 ≠ 0 := fun h => hnone (Or.inr (Or.inl h))
    have hc2 : c2 ≠ 0 := fun h => hnone (Or.inr (Or.inr h))
    have hge2 : 2 ≤ cardFin 8 (fun r => lin c0 c1 c2 r = 0) :=
      le_cardFin_of_inj _ (fun i : Fin 2 => if i.val = 0 then r1 else r2)
        (fun i => by rcases i with ⟨iv, hi⟩; match iv with | 0 => exact h1 | 1 => exact h2)
        (fun i j hij => by
          rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
          match iv, jv with
          | 0, 0 | 1, 1 => rfl
          | 0, 1 => exact absurd hij hne
          | 1, 0 => exact absurd hij.symm hne)
    have hle1 := hcap7 hc0 hc1 hc2
    omega
  -- Three-point cap-6 contradiction helper:
  have hthree_contra : ∀ {c0 c1 c2 : F} {r1 r2 r3 : Fin 8}, (c1 ≠ 0 ∨ c2 ≠ 0) →
      r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      lin c0 c1 c2 r1 = 0 → lin c0 c1 c2 r2 = 0 → lin c0 c1 c2 r3 = 0 → False := by
    intro c0 c1 c2 r1 r2 r3 hnz h12 h13 h23 z1 z2 z3
    have hge3 : 3 ≤ cardFin 8 (fun r => lin c0 c1 c2 r = 0) :=
      le_cardFin_of_inj _ (fun i : Fin 3 => if i.val = 0 then r1 else if i.val = 1 then r2 else r3)
        (fun i => by rcases i with ⟨iv, hi⟩; match iv with | 0 => exact z1 | 1 => exact z2 | 2 => exact z3)
        (fun i j hij => by
          rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
          match iv, jv with
          | 0, 0 | 1, 1 | 2, 2 => rfl
          | 0, 1 => exact absurd hij h12
          | 0, 2 => exact absurd hij h13
          | 1, 0 => exact absurd hij.symm h12
          | 1, 2 => exact absurd hij h23
          | 2, 0 => exact absurd hij.symm h13
          | 2, 1 => exact absurd hij.symm h23)
    have hle2 := hcap6 (c0 := c0) hnz
    omega
  -- Claim A: Every `r` with `y r ≠ 0 ∧ z r ≠ 0` has `x r ≠ 0`!
  have hU_x_nz : ∀ r0 : Fin 8, y r0 ≠ 0 → z r0 ≠ 0 → x r0 ≠ 0 := by
    intro r0 hy0 hz0 hx0
    -- Every `r` with `x r ≠ 0` lies in `lin 0 (-z r0) (y r0) = 0`!
    have hall : ∀ r : Fin 8, x r ≠ 0 → lin 0 (-(z r0)) (y r0) r = 0 := by
      intro r hxr
      have hne : r0 ≠ r := fun h => by subst h; exact hxr hx0
      let c0 := y r0 * z r - z r0 * y r
      let c1 := z r0 * x r
      let c2 := -(y r0 * x r)
      have hz_r0 : lin c0 c1 c2 r0 = 0 := by
        dsimp only [lin, c0, c1, c2]; rw [hx0, Field.mul_zero, Field.zero_add, Field.neg_mul]
        rw [show z r0 * x r * y r0 = y r0 * x r * z r0 by ac_rfl, Field.add_neg_cancel]
      have hz_r : lin c0 c1 c2 r = 0 := by
        dsimp only [lin, c0, c1, c2]
        rw [Field.sub_mul, Field.neg_mul, Field.sub_eq_add_neg]
        have h1 : y r0 * z r * x r + -(z r0 * y r * x r) + z r0 * x r * y r + -(y r0 * x r * z r) =
                  (y r0 * z r * x r + -(y r0 * x r * z r)) + (-(z r0 * y r * x r) + z r0 * x r * y r) := by ac_rfl
        rw [h1, show y r0 * x r * z r = y r0 * z r * x r by ac_rfl,
            show z r0 * x r * y r = z r0 * y r * x r by ac_rfl,
            Field.add_neg_cancel, Field.neg_add_cancel, Field.add_zero]
      have hc1 : c1 ≠ 0 := Field.mul_ne_zero hz0 hxr
      have hc2 : c2 ≠ 0 := fun h => Field.mul_ne_zero hy0 hxr (Field.neg_eq_zero_iff.mp h)
      have hc0 : c0 = 0 := by
        rcases htwo_kill hne hz_r0 hz_r with h | h | h
        · exact h
        · exact absurd h hc1
        · exact absurd h hc2
      dsimp only [lin]
      rw [Field.zero_mul, Field.zero_add, Field.neg_mul, Field.add_comm, ← Field.sub_eq_add_neg]
      exact hc0
    have hkill_r0 : lin 0 (-(z r0)) (y r0) r0 = 0 := by
      dsimp only [lin]; rw [Field.zero_mul, Field.zero_add, Field.neg_mul, Field.mul_comm (z r0), Field.neg_add_cancel]
    have hle2 : cardFin 8 (fun r => lin 0 (-(z r0)) (y r0) r = 0) ≤ 2 :=
      hcap6 (Or.inr hy0)
    have hsplit := cardFin_split_idx r0 (fun r => lin 0 (-(z r0)) (y r0) r = 0)
    simp only [hkill_r0, ↓reduceIte] at hsplit
    have hmono : cardFin 8 (fun r => x r ≠ 0) ≤ cardFin 8 (fun r => lin 0 (-(z r0)) (y r0) r = 0 ∧ r ≠ r0) := by
      apply cardFin_mono; intro r hxr
      exact ⟨hall r hxr, fun h => by subst h; exact hxr hx0⟩
    have hx0_le5 : cardFin 8 (fun r => x r = 0) ≤ 5 := by
      have h := hcap3 (c0 := (1 : F)) Field.one_ne_zero
      have hiff : ∀ r : Fin 8, (lin 1 0 0 r = 0) ↔ (x r = 0) := by
        intro r; dsimp only [lin]; rw [Field.one_mul, Field.zero_mul, Field.add_zero, Field.zero_mul, Field.add_zero]
      rw [cardFin_congr hiff] at h; exact h
    have hcomp := cardFin_add_compl 8 (fun r => x r = 0)
    have hneq : cardFin 8 (fun r => x r ≠ 0) = cardFin 8 (fun r => ¬ (x r = 0)) := cardFin_congr (fun _ => Iff.rfl)
    omega
  -- Claim B: `U r := y r ≠ 0 ∧ z r ≠ 0` has `cardFin 8 U ≥ 4`!
  let U : Fin 8 → Prop := fun r => y r ≠ 0 ∧ z r ≠ 0
  have hy0_le2 : cardFin 8 (fun r => y r = 0) ≤ 2 := by
    have h := hcap6 (c0 := 0) (c1 := 1) (c2 := 0) (Or.inl Field.one_ne_zero)
    have hiff : ∀ r : Fin 8, (lin 0 1 0 r = 0) ↔ (y r = 0) := by
      intro r; dsimp only [lin]; rw [Field.zero_mul, Field.zero_add, Field.one_mul, Field.zero_mul, Field.add_zero]
    rw [cardFin_congr hiff] at h; exact h
  have hz0_le2 : cardFin 8 (fun r => z r = 0) ≤ 2 := by
    have h := hcap6 (c0 := 0) (c1 := 0) (c2 := 1) (Or.inr Field.one_ne_zero)
    have hiff : ∀ r : Fin 8, (lin 0 0 1 r = 0) ↔ (z r = 0) := by
      intro r; dsimp only [lin]; rw [Field.zero_mul, Field.zero_mul, Field.add_zero, Field.zero_add, Field.one_mul]
    rw [cardFin_congr hiff] at h; exact h
  have hU_compl : cardFin 8 U + cardFin 8 (fun r => y r = 0 ∨ z r = 0) = 8 := by
    have hc := cardFin_add_compl 8 U
    have hiff : ∀ r : Fin 8, (¬ U r) ↔ (y r = 0 ∨ z r = 0) := by
      intro r; dsimp only [U]; constructor
      · intro hn; by_cases hy : y r = 0
        · exact Or.inl hy
        · exact Or.inr (Classical.byContradiction (fun hz => hn ⟨hy, hz⟩))
      · rintro (hy | hz) ⟨hny, hnz⟩; exact hny hy; exact hnz hz
    rw [cardFin_congr hiff] at hc; exact hc
  have hor := cardFin_or_le 8 (fun r => y r = 0) (fun r => z r = 0)
  have hU_ge4 : 4 ≤ cardFin 8 U := by omega
  -- Normalized coordinates on `U`: `a r := x r * inv (z r)`, `b r := y r * inv (z r)`!
  let a : Fin 8 → F := fun r => x r * Field.inv (z r)
  let b : Fin 8 → F := fun r => y r * Field.inv (z r)
  have ha_mul : ∀ r, U r → a r * z r = x r := fun r hr => by
    dsimp only [a]; rw [Field.mul_assoc, Field.inv_mul_cancel hr.2, Field.mul_one]
  have hb_mul : ∀ r, U r → b r * z r = y r := fun r hr => by
    dsimp only [b]; rw [Field.mul_assoc, Field.inv_mul_cancel hr.2, Field.mul_one]
  have ha_nz : ∀ r, U r → a r ≠ 0 := fun r hr =>
    Field.mul_ne_zero (hU_x_nz r hr.1 hr.2) (Field.inv_ne_zero hr.2)
  have hb_nz : ∀ r, U r → b r ≠ 0 := fun r hr =>
    Field.mul_ne_zero hr.1 (Field.inv_ne_zero hr.2)
  -- Claim C: For distinct `r1, r2 ∈ U`, `b r2 = b r1 ∨ a r1 = a r2 ∨ a r2 * b r1 = a r1 * b r2`!
  have hU_pair : ∀ {r1 r2 : Fin 8}, U r1 → U r2 → r1 ≠ r2 →
      b r2 = b r1 ∨ a r1 = a r2 ∨ a r2 * b r1 = a r1 * b r2 := by
    intro r1 r2 hr1 hr2 hne
    let c0 := b r2 - b r1
    let c1 := a r1 - a r2
    let c2 := a r2 * b r1 - a r1 * b r2
    have hkill : ∀ r, U r → (b r = b r1 ∧ a r = a r1 ∨ b r = b r2 ∧ a r = a r2) → lin c0 c1 c2 r = 0 := by
      intro r hr hcase
      dsimp only [lin]
      rw [← ha_mul r hr, ← hb_mul r hr]
      have hfac : c0 * (a r * z r) + c1 * (b r * z r) + c2 * z r = (c0 * a r + c1 * b r + c2) * z r := by
        rw [Field.right_distrib, Field.right_distrib]; congr 1; congr 1 <;> ac_rfl
      rw [hfac]
      rcases hcase with ⟨hb', ha'⟩ | ⟨hb', ha'⟩
      · rw [hb', ha']; dsimp only [c0, c1, c2]
        rw [Field.sub_mul, Field.sub_mul, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
        have hz : b r2 * a r1 + -(b r1 * a r1) + (a r1 * b r1 + -(a r2 * b r1)) + (a r2 * b r1 + -(a r1 * b r2)) =
                  (b r2 * a r1 + -(a r1 * b r2)) + (-(b r1 * a r1) + a r1 * b r1) + (-(a r2 * b r1) + a r2 * b r1) := by ac_rfl
        rw [hz, show a r1 * b r2 = b r2 * a r1 by ac_rfl, show a r1 * b r1 = b r1 * a r1 by ac_rfl,
            Field.add_neg_cancel, Field.neg_add_cancel, Field.neg_add_cancel, Field.add_zero, Field.add_zero, Field.zero_mul]
      · rw [hb', ha']; dsimp only [c0, c1, c2]
        rw [Field.sub_mul, Field.sub_mul, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
        have hz : b r2 * a r2 + -(b r1 * a r2) + (a r1 * b r2 + -(a r2 * b r2)) + (a r2 * b r1 + -(a r1 * b r2)) =
                  (b r2 * a r2 + -(a r2 * b r2)) + (-(b r1 * a r2) + a r2 * b r1) + (a r1 * b r2 + -(a r1 * b r2)) := by ac_rfl
        rw [hz, show a r2 * b r2 = b r2 * a r2 by ac_rfl, show a r2 * b r1 = b r1 * a r2 by ac_rfl,
            Field.add_neg_cancel, Field.neg_add_cancel, Field.add_neg_cancel, Field.add_zero, Field.add_zero, Field.zero_mul]
    rcases htwo_kill hne (hkill r1 hr1 (Or.inl ⟨rfl, rfl⟩)) (hkill r2 hr2 (Or.inr ⟨rfl, rfl⟩)) with h | h | h
    · exact Or.inl (Field.eq_of_sub_eq_zero h)
    · exact Or.inr (Or.inl (Field.eq_of_sub_eq_zero h))
    · exact Or.inr (Or.inr (Field.eq_of_sub_eq_zero h))
  -- Claim D: Pick `r0 ∈ U`, form `H1, H2, H3` through `r0`, force `cardFin U = 4`, `r1, r2, r3` disjoint!
  obtain ⟨r0, hr0⟩ := exists_of_cardFin_pos (by omega : 0 < cardFin 8 U)
  let a0 := a r0; let b0 := b r0
  have ha0 : a0 ≠ 0 := ha_nz r0 hr0
  have hb0 : b0 ≠ 0 := hb_nz r0 hr0
  let H1 : Fin 8 → Prop := fun r => lin 0 1 (-b0) r = 0
  let H2 : Fin 8 → Prop := fun r => lin 1 0 (-a0) r = 0
  let H3 : Fin 8 → Prop := fun r => lin b0 (-a0) 0 r = 0
  have hr0_H1 : H1 r0 := by
    dsimp only [H1, lin]; rw [Field.zero_mul, Field.zero_add, Field.one_mul, Field.neg_mul, hb_mul r0 hr0, Field.add_neg_cancel]
  have hr0_H2 : H2 r0 := by
    dsimp only [H2, lin]; rw [Field.one_mul, Field.zero_mul, Field.add_zero, Field.neg_mul, ha_mul r0 hr0, Field.add_neg_cancel]
  have hr0_H3 : H3 r0 := by
    dsimp only [H3, lin]; rw [Field.zero_mul, Field.add_zero, Field.neg_mul, ← ha_mul r0 hr0, ← hb_mul r0 hr0]
    rw [show a0 * (b0 * z r0) = b0 * (a0 * z r0) by ac_rfl, Field.add_neg_cancel]
  have hH1_U : ∀ r, U r → (H1 r ↔ b r = b0) := fun r hr => by
    dsimp only [H1, lin]; rw [Field.zero_mul, Field.zero_add, Field.one_mul, Field.neg_mul, ← hb_mul r hr, ← Field.sub_eq_add_neg, ← Field.sub_mul]
    constructor
    · intro h; rcases Field.mul_eq_zero h with hs | hz
      · exact Field.eq_of_sub_eq_zero hs
      · exact absurd hz hr.2
    · intro h; rw [h, Field.sub_self, Field.zero_mul]
  have hH2_U : ∀ r, U r → (H2 r ↔ a r = a0) := fun r hr => by
    dsimp only [H2, lin]; rw [Field.one_mul, Field.zero_mul, Field.add_zero, Field.neg_mul, ← ha_mul r hr, ← Field.sub_eq_add_neg, ← Field.sub_mul]
    constructor
    · intro h; rcases Field.mul_eq_zero h with hs | hz
      · exact Field.eq_of_sub_eq_zero hs
      · exact absurd hz hr.2
    · intro h; rw [h, Field.sub_self, Field.zero_mul]
  have hH3_U : ∀ r, U r → (H3 r ↔ a r * b0 = a0 * b r) := fun r hr => by
    dsimp only [H3, lin]; rw [Field.zero_mul, Field.add_zero, Field.neg_mul, ← ha_mul r hr, ← hb_mul r hr]
    rw [show b0 * (a r * z r) = (a r * b0) * z r by ac_rfl,
        show a0 * (b r * z r) = (a0 * b r) * z r by ac_rfl, ← Field.sub_eq_add_neg, ← Field.sub_mul]
    constructor
    · intro h; rcases Field.mul_eq_zero h with hs | hz
      · exact Field.eq_of_sub_eq_zero hs
      · exact absurd hz hr.2
    · intro h; rw [h, Field.sub_self, Field.zero_mul]
  have hH1_cap : cardFin 8 (fun r => H1 r ∧ r ≠ r0) ≤ 1 := by
    have hle : cardFin 8 H1 ≤ 2 := hcap6 (c0 := 0) (c1 := 1) (c2 := -b0) (Or.inl Field.one_ne_zero)
    have hsp := cardFin_split_idx r0 H1; simp only [hr0_H1, ↓reduceIte] at hsp; omega
  have hH2_cap : cardFin 8 (fun r => H2 r ∧ r ≠ r0) ≤ 1 := by
    have hle : cardFin 8 H2 ≤ 2 := hcap6 (c0 := 1) (c1 := 0) (c2 := -a0) (Or.inr (fun h => ha0 (Field.neg_eq_zero_iff.mp h)))
    have hsp := cardFin_split_idx r0 H2; simp only [hr0_H2, ↓reduceIte] at hsp; omega
  have hH3_cap : cardFin 8 (fun r => H3 r ∧ r ≠ r0) ≤ 1 := by
    have hle : cardFin 8 H3 ≤ 2 := hcap6 (c0 := b0) (c1 := -a0) (c2 := 0) (Or.inl (fun h => ha0 (Field.neg_eq_zero_iff.mp h)))
    have hsp := cardFin_split_idx r0 H3; simp only [hr0_H3, ↓reduceIte] at hsp; omega
  have hU_sub : ∀ r, U r ∧ r ≠ r0 → (U r ∧ r ≠ r0 ∧ H1 r) ∨ (U r ∧ r ≠ r0 ∧ H2 r) ∨ (U r ∧ r ≠ r0 ∧ H3 r) := by
    rintro r ⟨hr, hne⟩
    rcases hU_pair hr0 hr hne.symm with h | h | h
    · exact Or.inl ⟨hr, hne, (hH1_U r hr).mpr h⟩
    · exact Or.inr (Or.inl ⟨hr, hne, (hH2_U r hr).mpr h.symm⟩)
    · exact Or.inr (Or.inr ⟨hr, hne, (hH3_U r hr).mpr h⟩)
  let c1 := cardFin 8 (fun r => U r ∧ r ≠ r0 ∧ H1 r)
  let c2 := cardFin 8 (fun r => U r ∧ r ≠ r0 ∧ H2 r)
  let c3 := cardFin 8 (fun r => U r ∧ r ≠ r0 ∧ H3 r)
  have hc1_le : c1 ≤ 1 := Nat.le_trans (cardFin_mono (fun _ ⟨_, hne, h1⟩ => ⟨h1, hne⟩)) hH1_cap
  have hc2_le : c2 ≤ 1 := Nat.le_trans (cardFin_mono (fun _ ⟨_, hne, h2⟩ => ⟨h2, hne⟩)) hH2_cap
  have hc3_le : c3 ≤ 1 := Nat.le_trans (cardFin_mono (fun _ ⟨_, hne, h3⟩ => ⟨h3, hne⟩)) hH3_cap
  have hU_rem : 3 ≤ cardFin 8 (fun r => U r ∧ r ≠ r0) := by
    have hsp := cardFin_split_idx r0 U; simp only [hr0, ↓reduceIte] at hsp; omega
  have hsum_ge : cardFin 8 (fun r => U r ∧ r ≠ r0) ≤ c1 + c2 + c3 := by
    have hm := cardFin_mono hU_sub
    have ho1 := cardFin_or_le 8 (fun r => U r ∧ r ≠ r0 ∧ H1 r) (fun r => (U r ∧ r ≠ r0 ∧ H2 r) ∨ (U r ∧ r ≠ r0 ∧ H3 r))
    have ho2 := cardFin_or_le 8 (fun r => U r ∧ r ≠ r0 ∧ H2 r) (fun r => U r ∧ r ≠ r0 ∧ H3 r)
    omega
  -- Therefore `c1 = 1, c2 = 1, c3 = 1` AND `cardFin 8 U = 4` AND `cardFin 8 (fun r => y r = 0) = 2`!
  have hc1_pos : 0 < c1 := by omega
  have hc2_pos : 0 < c2 := by omega
  have hc3_pos : 0 < c3 := by omega
  have hU_eq4 : cardFin 8 U = 4 := by
    have hsp := cardFin_split_idx r0 U; simp only [hr0, ↓reduceIte] at hsp; omega
  obtain ⟨r1, hr1U, hr1_ne0, hr1_H1⟩ := exists_of_cardFin_pos hc1_pos
  obtain ⟨r2, hr2U, hr2_ne0, hr2_H2⟩ := exists_of_cardFin_pos hc2_pos
  obtain ⟨r3, hr3U, hr3_ne0, hr3_H3⟩ := exists_of_cardFin_pos hc3_pos
  -- No `r ∈ U \ {r0}` can have `a r = a0 ∧ b r = b0` (else `r` fills all 3 of `H1, H2, H3`, forcing `cardFin U ≤ 2`)!
  have hno_dup : ∀ r, U r → r ≠ r0 → ¬ (a r = a0 ∧ b r = b0) := by
    intro r hr hne ⟨ha', hb'⟩
    have h1 : H1 r := (hH1_U r hr).mpr hb'
    have h2 : H2 r := (hH2_U r hr).mpr ha'
    have h3' : H3 r := (hH3_U r hr).mpr (by rw [ha', hb'])
    -- Then EVERY `r' ∈ U \ {r0}` must equal `r`!
    have hall_eq : ∀ r', U r' ∧ r' ≠ r0 → r' = r := by
      rintro r' ⟨hr', hne'⟩
      apply Classical.byContradiction; intro hrr'
      rcases hU_sub r' ⟨hr', hne'⟩ with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩
      · exact hthree_contra (c0 := 0) (c1 := 1) (c2 := -b0) (Or.inl Field.one_ne_zero)
          hne.symm hne'.symm (Ne.symm hrr') hr0_H1 h1 h'
      · exact hthree_contra (c0 := 1) (c1 := 0) (c2 := -a0)
          (Or.inr (fun h => ha0 (Field.neg_eq_zero_iff.mp h)))
          hne.symm hne'.symm (Ne.symm hrr') hr0_H2 h2 h'
      · exact hthree_contra (c0 := b0) (c1 := -a0) (c2 := 0)
          (Or.inl (fun h => ha0 (Field.neg_eq_zero_iff.mp h)))
          hne.symm hne'.symm (Ne.symm hrr') hr0_H3 h3' h'
    have hle1 : cardFin 8 (fun r' => U r' ∧ r' ≠ r0) ≤ 1 := by
      have hm := cardFin_mono hall_eq
      rw [cardFin_eq_singleton r] at hm; exact hm
    omega
  have hb1 : b r1 = b0 := (hH1_U r1 hr1U).mp hr1_H1
  have ha1_ne : a r1 ≠ a0 := fun h => hno_dup r1 hr1U hr1_ne0 ⟨h, hb1⟩
  have ha2 : a r2 = a0 := (hH2_U r2 hr2U).mp hr2_H2
  have hb2_ne : b r2 ≠ b0 := fun h => hno_dup r2 hr2U hr2_ne0 ⟨ha2, h⟩
  have h3_rel : a r3 * b0 = a0 * b r3 := (hH3_U r3 hr3U).mp hr3_H3
  have ha3_ne : a r3 ≠ a0 := fun h => by
    rw [h] at h3_rel
    have hb3 : b r3 = b0 := (Field.mul_left_cancel ha0 h3_rel).symm
    exact hno_dup r3 hr3U hr3_ne0 ⟨h, hb3⟩
  have hb3_ne : b r3 ≠ b0 := fun h => by
    rw [h] at h3_rel
    have ha3 : a r3 = a0 := Field.mul_right_cancel hb0 h3_rel
    exact hno_dup r3 hr3U hr3_ne0 ⟨ha3, h⟩
  let t : F := a r3 * Field.inv a0
  have ht_ne0 : t ≠ 0 := Field.mul_ne_zero (ha_nz r3 hr3U) (Field.inv_ne_zero ha0)
  have ht_ne1 : t ≠ 1 := fun h => ha3_ne (by
    have hm := congrArg (fun u => u * a0) h
    dsimp only [t] at hm
    rw [Field.mul_assoc, Field.inv_mul_cancel ha0, Field.mul_one, Field.one_mul] at hm
    exact hm)
  have ha3_eq : a r3 = t * a0 := by
    dsimp only [t]; rw [Field.mul_assoc, Field.inv_mul_cancel ha0, Field.mul_one]
  have hb3_eq : b r3 = t * b0 := by
    apply Field.mul_left_cancel ha0
    rw [← h3_rel, ha3_eq]; ac_rfl
  -- Pair `(r3, r1)` ⇒ `a r1 = t * a0`:
  have hr31 : r3 ≠ r1 := fun h => by subst h; exact hb3_ne hb1
  have ha1_eq : a r1 = t * a0 := by
    rcases hU_pair hr3U hr1U hr31 with h | h | h
    · exact absurd (by rw [hb1] at h; exact h.symm) hb3_ne
    · rw [← ha3_eq]; exact h.symm
    · rw [ha3_eq, hb3_eq, hb1] at h
      have h1 : (t * b0) * a r1 = (t * b0) * a0 := by
        calc (t * b0) * a r1 = a r1 * (t * b0) := by ac_rfl
          _ = t * a0 * b0 := h
          _ = (t * b0) * a0 := by ac_rfl
      exact absurd (Field.mul_left_cancel (Field.mul_ne_zero ht_ne0 hb0) h1) ha1_ne
  -- Pair `(r3, r2)` ⇒ `b r2 = t * b0`:
  have hr32 : r3 ≠ r2 := fun h => by subst h; exact ha3_ne ha2
  have hb2_eq : b r2 = t * b0 := by
    rcases hU_pair hr3U hr2U hr32 with h | h | h
    · rw [← hb3_eq]; exact h
    · exact absurd (by rw [ha2] at h; exact h) ha3_ne
    · rw [ha3_eq, hb3_eq, ha2] at h
      have h1 : (t * a0) * b r2 = (t * a0) * b0 := by
        calc (t * a0) * b r2 = t * a0 * b r2 := rfl
          _ = a0 * (t * b0) := h.symm
          _ = (t * a0) * b0 := by ac_rfl
      exact absurd (Field.mul_left_cancel (Field.mul_ne_zero ht_ne0 ha0) h1) hb2_ne
  -- Pair `(r1, r2)` ⇒ `t * t = 1` ⇒ `t = -1`:
  have hr12 : r1 ≠ r2 := fun h => by subst h; exact ha1_ne ha2
  have ht_sq : t * t = 1 := by
    rcases hU_pair hr1U hr2U hr12 with h | h | h
    · rw [hb1] at h; exact absurd h hb2_ne
    · rw [ha2] at h; exact absurd h ha1_ne
    · rw [ha1_eq, hb1, ha2, hb2_eq] at h
      have h1 : (a0 * b0) * (t * t) = (a0 * b0) * 1 := by
        calc (a0 * b0) * (t * t) = t * a0 * (t * b0) := by ac_rfl
          _ = a0 * b0 := h.symm
          _ = (a0 * b0) * 1 := (Field.mul_one _).symm
      exact Field.mul_left_cancel (Field.mul_ne_zero ha0 hb0) h1
  have ht_neg1 : t = -(1 : F) := by
    have hfac : (t - 1) * (t + 1) = 0 := by
      rw [Field.sub_mul, Field.left_distrib, Field.left_distrib, Field.one_mul, Field.mul_one, Field.one_mul,
          ht_sq, Field.sub_eq_add_neg, Field.neg_add]
      have h1 : 1 + t + (-t + -1) = (1 + -1) + (t + -t) := by ac_rfl
      rw [h1, Field.add_neg_cancel, Field.add_neg_cancel, Field.add_zero]
    rcases Field.mul_eq_zero hfac with h | h
    · exact absurd (Field.eq_of_sub_eq_zero h) ht_ne1
    · exact Field.neg_unique (by rw [Field.add_comm]; exact h)
  -- Finally, `cardFin 8 (fun r => y r = 0) = 2 > 0`, pick `w` with `y w = 0`!
  have hy0_pos : 0 < cardFin 8 (fun r => y r = 0) := by omega
  obtain ⟨w, hyw⟩ := exists_of_cardFin_pos hy0_pos
  have hw_ne0 : w ≠ r0 := fun h => by subst h; exact hr0.1 hyw
  have hw_ne1 : w ≠ r1 := fun h => by subst h; exact hr1U.1 hyw
  have hw_ne3 : w ≠ r3 := fun h => by subst h; exact hr3U.1 hyw
  -- Check `x w ≠ 0` (else `w ∈ H3`, giving 3 points `{r0, r3, w}` in `H3`)!
  have hxw_nz : x w ≠ 0 := by
    intro hxw
    have hw_H3 : H3 w := by
      dsimp only [H3, lin]; rw [hxw, hyw, Field.mul_zero, Field.mul_zero, Field.zero_mul, Field.add_zero, Field.add_zero]
    exact hthree_contra (c0 := b0) (c1 := -a0) (c2 := 0)
      (Or.inl (fun h => ha0 (Field.neg_eq_zero_iff.mp h)))
      hr3_ne0.symm hw_ne0.symm hw_ne3.symm hr0_H3 hr3_H3 hw_H3
  -- Check `z w ≠ 0` (else `w ∈ H1`, giving 3 points `{r0, r1, w}` in `H1`)!
  have hzw_nz : z w ≠ 0 := by
    intro hzw
    have hw_H1 : H1 w := by
      dsimp only [H1, lin]; rw [hyw, hzw, Field.zero_mul, Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero]
    exact hthree_contra (c0 := 0) (c1 := 1) (c2 := -b0) (Or.inl Field.one_ne_zero)
      hr1_ne0.symm hw_ne0.symm hw_ne1.symm hr0_H1 hr1_H1 hw_H1
  -- Now `x w ≠ 0, y w = 0, z w ≠ 0`: cross-product with `r0` gives `a w = a0`, with `r1` gives `a w = -a0`!
  let aw := x w * Field.inv (z w)
  have haw_mul : aw * z w = x w := by dsimp only [aw]; rw [Field.mul_assoc, Field.inv_mul_cancel hzw_nz, Field.mul_one]
  have haw_nz : aw ≠ 0 := Field.mul_ne_zero hxw_nz (Field.inv_ne_zero hzw_nz)
  have hcross_w : ∀ r, U r → b r = b0 → w ≠ r → aw = a r := by
    intro r hr hbr hne
    let d0 := -b0
    let d1 := a r - aw
    let d2 := aw * b0
    have hkw : lin d0 d1 d2 w = 0 := by
      dsimp only [lin, d0, d1, d2]
      rw [hyw, Field.mul_zero, Field.add_zero, Field.neg_mul, ← haw_mul]
      rw [show aw * b0 * z w = b0 * (aw * z w) by ac_rfl, Field.neg_add_cancel]
    have hkr : lin d0 d1 d2 r = 0 := by
      dsimp only [lin, d0, d1, d2]
      rw [← ha_mul r hr, ← hb_mul r hr, hbr]
      have hfac : (-b0) * (a r * z r) + (a r - aw) * (b0 * z r) + (aw * b0) * z r =
                  (-b0 * a r + (a r - aw) * b0 + aw * b0) * z r := by
        rw [Field.right_distrib, Field.right_distrib]; congr 1; congr 1 <;> ac_rfl
      rw [hfac, Field.neg_mul, Field.sub_mul, Field.sub_eq_add_neg]
      have hz : -(b0 * a r) + (a r * b0 + -(aw * b0)) + aw * b0 =
                (-(b0 * a r) + a r * b0) + (-(aw * b0) + aw * b0) := by ac_rfl
      rw [hz, show a r * b0 = b0 * a r by ac_rfl, Field.neg_add_cancel, Field.neg_add_cancel,
          Field.add_zero, Field.zero_mul]
    have hd0 : d0 ≠ 0 := fun h => hb0 (Field.neg_eq_zero_iff.mp h)
    have hd2 : d2 ≠ 0 := Field.mul_ne_zero haw_nz hb0
    rcases htwo_kill hne hkw hkr with h | h | h
    · exact absurd h hd0
    · exact (Field.eq_of_sub_eq_zero h).symm
    · exact absurd h hd2
  have haw_eq0 : aw = a0 := hcross_w r0 hr0 rfl hw_ne0
  have haw_eq1 : aw = a r1 := hcross_w r1 hr1U hb1 hw_ne1
  rw [haw_eq0, ha1_eq, ht_neg1, Field.neg_mul, Field.one_mul] at haw_eq1
  -- `a0 = -a0 ⇒ 1 = -1 = t`, contradicting `ht_ne1`!
  have h1neg1 : (1 : F) = -(1 : F) := by
    apply Field.mul_right_cancel ha0
    rw [Field.one_mul, Field.neg_mul, Field.one_mul]; exact haw_eq1
  exact ht_ne1 (by rw [ht_neg1, ← h1neg1])

/-- **Exact Rational Tensor & Waring Rank of `D_{1, 2, 2}` (`monomial_122_exact_rank_qrat`):**
Over `QRat`, `R_{QRat}(D_{1, 2, 2}) = R^{sym}_{QRat}(D_{1, 2, 2}) = 9`. -/
theorem monomial_122_exact_rank_qrat :
    HasSymRank (monomialTensor (F := QRat) (d := 5) (exp3 1 2 2)) 9 ∧
    ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 5) (exp3 1 2 2)) R → 9 ≤ R := by
  have hub := monomial_waring_ub_qrat (k := 2) (exp2 2 2) (fun i => by
    rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 => simp [exp2])
  have hprod : finProdNat 2 (fun i : Fin 2 => exp2 2 2 i + 1) = 9 := by simp [finProdNat, exp2]
  have hd : 1 + finSumNat 2 (exp2 2 2) = 5 := by simp [finSumNat, exp2]
  have he : consExp 1 (exp2 2 2) = exp3 1 2 2 := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp [consExp, exp2, exp3]
  rw [hprod, he] at hub
  have hub5 : HasSymRank (monomialTensor (F := QRat) (d := 5) (exp3 1 2 2)) 9 := by
    rw [hd] at hub; exact hub
  exact ⟨hub5, fun _ hR => monomial_122_rank_lb (QRat.charZero 3 (by omega)) hR⟩

end Monomial122

/-! ## 2. Exact Tensor Rank of `D_{1, 1, 1, 2}` (`char ∉ {2, 3}`, including `GF5`) -/

section Monomial1112

variable {F : Type} [Field F]

private theorem fin4_exists_two_other (a b : Fin 4) (hab : a ≠ b) :
    ∃ m1 m2 : Fin 4, m1 ≠ m2 ∧ m1 ≠ a ∧ m1 ≠ b ∧ m2 ≠ a ∧ m2 ≠ b := by
  have fn : ∀ {u v : Fin 4}, u.val ≠ v.val → u ≠ v := fun h he => h (congrArg Fin.val he)
  rcases a with ⟨av, _⟩; rcases b with ⟨bv, _⟩
  match av, bv with
  | 0, 1 | 1, 0 => exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 0, 2 | 2, 0 => exact ⟨⟨1, by omega⟩, ⟨3, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 0, 3 | 3, 0 => exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 1, 2 | 2, 1 => exact ⟨⟨0, by omega⟩, ⟨3, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 1, 3 | 3, 1 => exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 2, 3 | 3, 2 => exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega), fn (by dsimp; omega)⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hab

private theorem fin3_exists_third (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := by
  have fn : ∀ {u v : Fin 3}, u.val ≠ v.val → u ≠ v := fun h he => h (congrArg Fin.val he)
  rcases a with ⟨v0, _⟩; rcases b with ⟨v1, _⟩
  match v0, v1 with
  | 0, 1 | 1, 0 => exact ⟨⟨2, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fun k => by rcases k with ⟨kv, _⟩; match kv with | 0 | 1 | 2 => simp⟩
  | 0, 2 | 2, 0 => exact ⟨⟨1, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fun k => by rcases k with ⟨kv, _⟩; match kv with | 0 | 1 | 2 => simp⟩
  | 1, 2 | 2, 1 => exact ⟨⟨0, by omega⟩, fn (by dsimp; omega), fn (by dsimp; omega), fun k => by rcases k with ⟨kv, _⟩; match kv with | 0 | 1 | 2 => simp⟩
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hab

/-- Abstract caps structure for 11 points in `F^4` arising from a rank-11 decomposition of `D_{1,1,1,2}`. -/
private structure Caps1112 (F : Type) [Field F] (p : Fin 11 → Fin 4 → F) : Prop where
  cap9 : ∀ c : Fin 4 → F,
    c ⟨0, by omega⟩ ≠ 0 → c ⟨1, by omega⟩ ≠ 0 → c ⟨2, by omega⟩ ≠ 0 → c ⟨3, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 2
  cap8 : ∀ c : Fin 4 → F, c ⟨3, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 3
  capAny : ∀ c : Fin 4 → F, (∃ a : Fin 4, c a ≠ 0) →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 5

private theorem d1112_fi_nz_rem {p : Fin 11 → Fin 4 → F} (C : Caps1112 F p)
    {idx : Fin 4 → Fin 11} {f : Fin 4 → Fin 4 → F}
    (hf_left : ∀ i j : Fin 4, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (i : Fin 4) (hfi3 : f i ⟨3, by omega⟩ ≠ 0)
    (y : Fin 11) (hy : ¬ ∃ m : Fin 4, idx m = y) :
    dotF (f i) (p y) ≠ 0 := by
  intro h0
  have hidx_inj := basis_idx_inj hf_left
  let e4 : Fin 4 → Fin 11 := fun s =>
    if hs : s.val < 3 then idx (removeIdx i ⟨s.val, hs⟩) else y
  have hge4 : 4 ≤ cardFin 11 (fun r => dotF (f i) (p r) = 0) :=
    le_cardFin_of_inj (fun r => dotF (f i) (p r) = 0) e4
      (fun s => by
        dsimp only [e4]; by_cases hs : s.val < 3
        · simp only [hs, ↓reduceDIte]; rw [hf_left i (removeIdx i ⟨s.val, hs⟩)]
          simp [Ne.symm (removeIdx_ne i _)]
        · simp only [hs, ↓reduceDIte]; exact h0)
      (fun s1 s2 heq => by
        dsimp only [e4] at heq; by_cases h1 : s1.val < 3 <;> by_cases h2 : s2.val < 3
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by have := congrArg Fin.val (removeIdx_inj i (hidx_inj _ _ heq)); exact this)
        · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd ⟨removeIdx i ⟨s1.val, h1⟩, heq⟩ hy
        · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd ⟨removeIdx i ⟨s2.val, h2⟩, heq.symm⟩ hy
        · exact Fin.ext (by have := s1.isLt; have := s2.isLt; omega))
  have hle3 := C.cap8 (f i) hfi3
  omega

/-- Key Pencil Lemma for `D_{1,1,1,2}`: any pair `i ≠ j` with `f i 3 ≠ 0` shares a zero coordinate in `Fin 3`. -/
private theorem d1112_pencil_shared_zero {p : Fin 11 → Fin 4 → F} (C : Caps1112 F p)
    {idx : Fin 4 → Fin 11} {f : Fin 4 → Fin 4 → F}
    (hf_left : ∀ i j : Fin 4, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (i j : Fin 4) (hij : i ≠ j) (hfi3 : f i ⟨3, by omega⟩ ≠ 0) :
    ∃ k : Fin 3, f i k.castSucc = 0 ∧ f j k.castSucc = 0 := by
  have hidx_inj := basis_idx_inj hf_left
  let inB : Fin 11 → Prop := fun r => ∃ m : Fin 4, idx m = r
  have hinB_eq4 : cardFin 11 inB = 4 := cardFin_inBasis idx hidx_inj
  have hnotB_eq7 : cardFin 11 (fun r => ¬ inB r) = 7 := by
    have hc := cardFin_add_compl 11 inB; omega
  let t_bad : F := f j ⟨3, by omega⟩ * Field.inv (f i ⟨3, by omega⟩)
  let h_bad : Fin 4 → F := fun a => f j a - t_bad * f i a
  have hbad_nz : ∃ a : Fin 4, h_bad a ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ a : Fin 4, h_bad a = 0 := fun a => Classical.byContradiction (fun h => hnone ⟨a, h⟩)
    have hdot : dotF h_bad (p (idx j)) = 0 := by
      unfold dotF; rw [finSum_congr (fun a => by rw [hall a, Field.zero_mul]), finSum_const_zero]
    have hdot1 : dotF h_bad (p (idx j)) = 1 := by
      dsimp only [h_bad]; rw [dotF_sub_left, dotF_scale_left, hf_left j j, hf_left i j]
      simp only [↓reduceIte, hij, Field.mul_zero, Field.sub_zero]
    rw [hdot1] at hdot; exact Field.one_ne_zero hdot
  obtain ⟨m1, m2, hm12, hm1i, hm1j, hm2i, hm2j⟩ := fin4_exists_two_other i j hij
  have hbad_m1 : dotF h_bad (p (idx m1)) = 0 := by
    dsimp only [h_bad]; rw [dotF_sub_left, dotF_scale_left, hf_left j m1, hf_left i m1]
    simp [Ne.symm hm1j, Ne.symm hm1i, Field.mul_zero, Field.sub_self]
  have hbad_m2 : dotF h_bad (p (idx m2)) = 0 := by
    dsimp only [h_bad]; rw [dotF_sub_left, dotF_scale_left, hf_left j m2, hf_left i m2]
    simp [Ne.symm hm2j, Ne.symm hm2i, Field.mul_zero, Field.sub_self]
  have hbad_rem_le3 : cardFin 11 (fun r => ¬ inB r ∧ dotF h_bad (p r) = 0) ≤ 3 := by
    have h := cardFin_nonbasis_sub2 idx hidx_inj (fun r => dotF h_bad (p r) = 0) m1 m2 hm12
      (C.capAny h_bad hbad_nz) hbad_m1 hbad_m2
    change cardFin 11 (fun r => ¬ inB r ∧ dotF h_bad (p r) = 0) + 2 ≤ 5 at h
    omega
  let Good : Fin 11 → Prop := fun r => ¬ inB r ∧ dotF h_bad (p r) ≠ 0
  have hGood_ge4 : 4 ≤ cardFin 11 Good := by
    have hsub : ∀ r : Fin 11, ¬ inB r → (¬ inB r ∧ dotF h_bad (p r) = 0) ∨ Good r := fun r hnb => by
      by_cases h0 : dotF h_bad (p r) = 0; exact Or.inl ⟨hnb, h0⟩; exact Or.inr ⟨hnb, h0⟩
    have hm := cardFin_mono hsub
    have ho := cardFin_or_le 11 (fun r => ¬ inB r ∧ dotF h_bad (p r) = 0) Good
    omega
  obtain ⟨eG, heGP, heGinj, _⟩ := cardFin_enum 11 Good
  let tOf : Fin 11 → F := fun y => dotF (f j) (p y) * Field.inv (dotF (f i) (p y))
  let hOf : Fin 11 → Fin 4 → F := fun y a => f j a - tOf y * f i a
  have hhOf_3_nz : ∀ y, Good y → hOf y ⟨3, by omega⟩ ≠ 0 := by
    intro y ⟨hnb, hbnz⟩ h0
    have hfi_y := d1112_fi_nz_rem C hf_left i hfi3 y hnb
    have ht_eq : tOf y = t_bad := by
      have h1 : f j ⟨3, by omega⟩ = tOf y * f i ⟨3, by omega⟩ := Field.eq_of_sub_eq_zero h0
      have h2 : tOf y * f i ⟨3, by omega⟩ = t_bad * f i ⟨3, by omega⟩ := by
        dsimp only [t_bad]; rw [Field.mul_assoc (f j ⟨3, by omega⟩), Field.inv_mul_cancel hfi3, Field.mul_one]; exact h1.symm
      exact Field.mul_right_cancel hfi3 h2
    apply hbnz; dsimp only [h_bad]
    rw [dotF_sub_left, dotF_scale_left, ← ht_eq]; dsimp only [tOf]
    rw [Field.mul_assoc, Field.inv_mul_cancel hfi_y, Field.mul_one, Field.sub_self]
  have hhOf_kill_y : ∀ y, Good y → dotF (hOf y) (p y) = 0 := fun y ⟨hnb, _⟩ => by
    dsimp only [hOf, tOf]
    rw [dotF_sub_left, dotF_scale_left, Field.mul_assoc,
        Field.inv_mul_cancel (d1112_fi_nz_rem C hf_left i hfi3 y hnb), Field.mul_one, Field.sub_self]
  have hhOf_kill_m1 : ∀ y, dotF (hOf y) (p (idx m1)) = 0 := fun y => by
    dsimp only [hOf]; rw [dotF_sub_left, dotF_scale_left, hf_left j m1, hf_left i m1]
    simp [Ne.symm hm1j, Ne.symm hm1i, Field.mul_zero, Field.sub_self]
  have hhOf_kill_m2 : ∀ y, dotF (hOf y) (p (idx m2)) = 0 := fun y => by
    dsimp only [hOf]; rw [dotF_sub_left, dotF_scale_left, hf_left j m2, hf_left i m2]
    simp [Ne.symm hm2j, Ne.symm hm2i, Field.mul_zero, Field.sub_self]
  have htOf_inj : ∀ {y1 y2 : Fin 11}, Good y1 → Good y2 → y1 ≠ y2 → tOf y1 ≠ tOf y2 := by
    intro y1 y2 hg1 hg2 hne hteq
    have hkill_y2 : dotF (hOf y1) (p y2) = 0 := by
      have heq : hOf y1 = hOf y2 := by funext a; dsimp only [hOf]; rw [hteq]
      rw [heq]; exact hhOf_kill_y y2 hg2
    let e4 : Fin 4 → Fin 11 := fun s =>
      match s.val with | 0 => idx m1 | 1 => idx m2 | 2 => y1 | _ => y2
    have hge4 := le_cardFin_of_inj (fun r => dotF (hOf y1) (p r) = 0) e4
      (fun s => by rcases s with ⟨sv, _⟩; match sv with | 0 => exact hhOf_kill_m1 y1 | 1 => exact hhOf_kill_m2 y1 | 2 => exact hhOf_kill_y y1 hg1 | 3 => exact hkill_y2)
      (fun s1 s2 heq => by
        rcases s1 with ⟨v1, _⟩; rcases s2 with ⟨v2, _⟩
        match v1, v2 with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
        | 0, 1 => exact absurd (hidx_inj m1 m2 heq) hm12
        | 1, 0 => exact absurd (hidx_inj m2 m1 heq).symm hm12
        | 0, 2 => exact absurd ⟨m1, heq⟩ hg1.1
        | 2, 0 => exact absurd ⟨m1, heq.symm⟩ hg1.1
        | 0, 3 => exact absurd ⟨m1, heq⟩ hg2.1
        | 3, 0 => exact absurd ⟨m1, heq.symm⟩ hg2.1
        | 1, 2 => exact absurd ⟨m2, heq⟩ hg1.1
        | 2, 1 => exact absurd ⟨m2, heq.symm⟩ hg1.1
        | 1, 3 => exact absurd ⟨m2, heq⟩ hg2.1
        | 3, 1 => exact absurd ⟨m2, heq.symm⟩ hg2.1
        | 2, 3 => exact absurd heq hne
        | 3, 2 => exact absurd heq.symm hne)
    have hle3 := C.cap8 (hOf y1) (hhOf_3_nz y1 hg1)
    omega
  have hhOf_zero3 : ∀ y, Good y → ∃ k : Fin 3, hOf y k.castSucc = 0 := by
    intro y hgy
    let e3 : Fin 3 → Fin 11 := fun s => match s.val with | 0 => idx m1 | 1 => idx m2 | _ => y
    have hge3 : 3 ≤ cardFin 11 (fun r => dotF (hOf y) (p r) = 0) :=
      le_cardFin_of_inj (fun r => dotF (hOf y) (p r) = 0) e3
        (fun s => by rcases s with ⟨sv, _⟩; match sv with | 0 => exact hhOf_kill_m1 y | 1 => exact hhOf_kill_m2 y | 2 => exact hhOf_kill_y y hgy)
        (fun s1 s2 heq => by
          rcases s1 with ⟨v1, _⟩; rcases s2 with ⟨v2, _⟩
          match v1, v2 with
          | 0, 0 | 1, 1 | 2, 2 => rfl
          | 0, 1 => exact absurd (hidx_inj m1 m2 heq) hm12
          | 1, 0 => exact absurd (hidx_inj m2 m1 heq).symm hm12
          | 0, 2 => exact absurd ⟨m1, heq⟩ hgy.1
          | 2, 0 => exact absurd ⟨m1, heq.symm⟩ hgy.1
          | 1, 2 => exact absurd ⟨m2, heq⟩ hgy.1
          | 2, 1 => exact absurd ⟨m2, heq.symm⟩ hgy.1)
    apply Classical.byContradiction; intro hnone
    have hc0 : hOf y ⟨0, by omega⟩ ≠ 0 := fun h => hnone ⟨⟨0, by omega⟩, h⟩
    have hc1 : hOf y ⟨1, by omega⟩ ≠ 0 := fun h => hnone ⟨⟨1, by omega⟩, h⟩
    have hc2 : hOf y ⟨2, by omega⟩ ≠ 0 := fun h => hnone ⟨⟨2, by omega⟩, h⟩
    have hle2 := C.cap9 (hOf y) hc0 hc1 hc2 (hhOf_3_nz y hgy)
    omega
  let y0 := eG ⟨0, by omega⟩; let y1 := eG ⟨1, by omega⟩
  let y2 := eG ⟨2, by omega⟩; let y3 := eG ⟨3, by omega⟩
  obtain ⟨k0, hk0⟩ := hhOf_zero3 y0 (heGP ⟨0, by omega⟩)
  obtain ⟨k1, hk1⟩ := hhOf_zero3 y1 (heGP ⟨1, by omega⟩)
  obtain ⟨k2, hk2⟩ := hhOf_zero3 y2 (heGP ⟨2, by omega⟩)
  obtain ⟨k3, hk3⟩ := hhOf_zero3 y3 (heGP ⟨3, by omega⟩)
  have hfinish : ∀ {ya yb : Fin 11} {k : Fin 3}, Good ya → Good yb → ya ≠ yb →
      hOf ya k.castSucc = 0 → hOf yb k.castSucc = 0 → f i k.castSucc = 0 ∧ f j k.castSucc = 0 := by
    intro ya yb k hga hgb hne ha hb
    have htd : tOf yb - tOf ya ≠ 0 := fun h => htOf_inj hga hgb hne (Field.eq_of_sub_eq_zero h).symm
    have hsub : (tOf yb - tOf ya) * f i k.castSucc = 0 := by
      have hs : hOf ya k.castSucc - hOf yb k.castSucc = 0 := by rw [ha, hb, Field.sub_self]
      dsimp only [hOf] at hs
      rw [Field.sub_eq_add_neg, Field.neg_sub, Field.sub_eq_add_neg, Field.sub_eq_add_neg] at hs
      have h1 : f j k.castSucc + -(tOf ya * f i k.castSucc) + (tOf yb * f i k.castSucc + -(f j k.castSucc)) =
                (f j k.castSucc + -(f j k.castSucc)) + (tOf yb * f i k.castSucc + -(tOf ya * f i k.castSucc)) := by ac_rfl
      rw [h1, Field.add_neg_cancel, Field.zero_add, ← Field.sub_eq_add_neg, ← Field.sub_mul] at hs
      exact hs
    have hfi0 : f i k.castSucc = 0 := by
      rcases Field.mul_eq_zero hsub with h | h; exact absurd h htd; exact h
    have hfj0 : f j k.castSucc = 0 := by
      dsimp only [hOf] at ha; rw [hfi0, Field.mul_zero, Field.sub_zero] at ha; exact ha
    exact ⟨hfi0, hfj0⟩
  have hy01 : y0 ≠ y1 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  have hy02 : y0 ≠ y2 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  have hy03 : y0 ≠ y3 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  have hy12 : y1 ≠ y2 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  have hy13 : y1 ≠ y3 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  have hy23 : y2 ≠ y3 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
  by_cases e01 : k0 = k1
  · rw [← e01] at hk1; exact ⟨k0, hfinish (heGP _) (heGP _) hy01 hk0 hk1⟩
  by_cases e02 : k0 = k2
  · rw [← e02] at hk2; exact ⟨k0, hfinish (heGP _) (heGP _) hy02 hk0 hk2⟩
  by_cases e03 : k0 = k3
  · rw [← e03] at hk3; exact ⟨k0, hfinish (heGP _) (heGP _) hy03 hk0 hk3⟩
  by_cases e12 : k1 = k2
  · rw [← e12] at hk2; exact ⟨k1, hfinish (heGP _) (heGP _) hy12 hk1 hk2⟩
  by_cases e13 : k1 = k3
  · rw [← e13] at hk3; exact ⟨k1, hfinish (heGP _) (heGP _) hy13 hk1 hk3⟩
  by_cases e23 : k2 = k3
  · rw [← e23] at hk3; exact ⟨k2, hfinish (heGP _) (heGP _) hy23 hk2 hk3⟩
  exfalso
  rcases k0 with ⟨v0, _⟩; rcases k1 with ⟨v1, _⟩; rcases k2 with ⟨v2, _⟩; rcases k3 with ⟨v3, _⟩
  have n01 : v0 ≠ v1 := fun h => e01 (Fin.ext h)
  have n02 : v0 ≠ v2 := fun h => e02 (Fin.ext h)
  have n03 : v0 ≠ v3 := fun h => e03 (Fin.ext h)
  have n12 : v1 ≠ v2 := fun h => e12 (Fin.ext h)
  have n13 : v1 ≠ v3 := fun h => e13 (Fin.ext h)
  have n23 : v2 ≠ v3 := fun h => e23 (Fin.ext h)
  omega

/-- For any basis drawn from `{p r 3 ≠ 0}`, every dual vector with `f i 3 ≠ 0` has unique nonzero coord in `Fin 3`. -/
private theorem d1112_supp1 {p : Fin 11 → Fin 4 → F} (C : Caps1112 F p)
    {idx : Fin 4 → Fin 11} {f : Fin 4 → Fin 4 → F}
    (hZ : ∀ m, p (idx m) ⟨3, by omega⟩ ≠ 0)
    (hf_left : ∀ i j : Fin 4, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (hf_right : ∀ a b : Fin 4, finSum 4 (fun i => p (idx i) a * f i b) = if a = b then 1 else 0)
    (i : Fin 4) (hfi3 : f i ⟨3, by omega⟩ ≠ 0) :
    ∃ k0 : Fin 3, f i k0.castSucc ≠ 0 ∧ ∀ k : Fin 3, k ≠ k0 → f i k.castSucc = 0 := by
  have hex_nz : ∃ k0 : Fin 3, f i k0.castSucc ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hz0 : f i ⟨0, by omega⟩ = 0 := Classical.byContradiction (fun h => hnone ⟨⟨0, by omega⟩, h⟩)
    have hz1 : f i ⟨1, by omega⟩ = 0 := Classical.byContradiction (fun h => hnone ⟨⟨1, by omega⟩, h⟩)
    have hz2 : f i ⟨2, by omega⟩ = 0 := Classical.byContradiction (fun h => hnone ⟨⟨2, by omega⟩, h⟩)
    let j : Fin 4 := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp [j] at this
      by_cases hi : i.val = 0 <;> simp [hi] at this <;> omega
    have hdot := hf_left i j
    simp only [hij, ↓reduceIte] at hdot
    unfold dotF at hdot; rw [finSum_4] at hdot
    rw [hz0, hz1, hz2, Field.zero_mul, Field.zero_mul, Field.zero_mul, Field.add_zero, Field.zero_add, Field.zero_add] at hdot
    exact Field.mul_ne_zero hfi3 (hZ j) hdot
  obtain ⟨k0, hk0⟩ := hex_nz
  refine ⟨k0, hk0, fun k1 hk10 => ?_⟩
  apply Classical.byContradiction; intro hk1
  obtain ⟨k2, _, _, hk_all⟩ := fin3_exists_third k0 k1 hk10.symm
  have hall_k2 : ∀ j : Fin 4, f j k2.castSucc = 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      let j' : Fin 4 := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hjj' : j ≠ j' := by
        intro h; have := congrArg Fin.val h; dsimp [j'] at this
        by_cases hj : j.val = 0 <;> simp [hj] at this <;> omega
      obtain ⟨k, hfk, _⟩ := d1112_pencil_shared_zero C hf_left j j' hjj' hfi3
      rcases hk_all k with rfl | rfl | rfl
      · exact absurd hfk hk0
      · exact absurd hfk hk1
      · exact hfk
    · obtain ⟨k, hfi_k, hfj_k⟩ := d1112_pencil_shared_zero C hf_left i j (Ne.symm hji) hfi3
      rcases hk_all k with rfl | rfl | rfl
      · exact absurd hfi_k hk0
      · exact absurd hfi_k hk1
      · exact hfj_k
  have hdiag := hf_right k2.castSucc k2.castSucc
  simp only [↓reduceIte] at hdiag
  have hzero : finSum 4 (fun j => p (idx j) k2.castSucc * f j k2.castSucc) = 0 := by
    rw [finSum_congr (fun j => by rw [hall_k2 j, Field.mul_zero]), finSum_const_zero]
  rw [hzero] at hdiag; exact Field.one_ne_zero hdiag.symm

/-- **Exact Tensor Rank Lower Bound for `D_{1, 1, 1, 2}` (`monomial_1112_rank_lb`):**
Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
`HasTensorRank D_{1, 1, 1, 2} R → 12 ≤ R`. -/
theorem monomial_1112_rank_lb (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {R : Nat} (hR : HasTensorRank (monomialTensor (F := F) (d := 5) (exp4 1 1 1 2)) R) :
    12 ≤ R := by
  apply Classical.byContradiction; intro hlt
  have h11 : HasTensorRank (monomialTensor (F := F) (d := 5) (exp4 1 1 1 2)) 11 :=
    hasTensorRank_mono hR (by omega)
  obtain ⟨v, hT⟩ := h11
  let p : Fin 11 → Fin 4 → F := fun r => v r ⟨0, by omega⟩
  have hcap_gen : ∀ (c : Fin 4 → F) (m : Nat),
      (∀ r', HasTensorRank (slice1112 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩)) r' → m ≤ r') →
      cardFin 11 (fun r => dotF c (p r) = 0) + m ≤ 11 := by
    intro c m hlb
    have hcon := contract0_D1112 (F := F) c
    exact contract0_hyperplane_cap (d := 3) v hT c (by rw [hcon]; exact hlb)
  have C : Caps1112 F p := {
    cap9 := fun c h0 h1 hc2 hc3 => by
      have h := hcap_gen c 9 (fun _ hr => slice1112_rank_ge_9 h2 h3 h0 h1 hc2 hc3 hr); omega
    cap8 := fun c hc3 => by
      have h := hcap_gen c 8 (fun _ hr => slice1112_rank_ge_8 hc3 hr); omega
    capAny := fun c ⟨a, ha⟩ => by
      by_cases hc3 : c ⟨3, by omega⟩ ≠ 0
      · have h := hcap_gen c 8 (fun _ hr => slice1112_rank_ge_8 hc3 hr); omega
      · have hc30 : c ⟨3, by omega⟩ = 0 := Classical.byContradiction hc3
        have hnz : c ⟨0, by omega⟩ ≠ 0 ∨ c ⟨1, by omega⟩ ≠ 0 ∨ c ⟨2, by omega⟩ ≠ 0 := by
          rcases a with ⟨av, _⟩; match av with
          | 0 => exact Or.inl ha | 1 => exact Or.inr (Or.inl ha)
          | 2 => exact Or.inr (Or.inr ha) | 3 => exact absurd hc30 ha
        have h := hcap_gen c 6 (fun _ hr => by rw [hc30] at hr; exact slice1112_rank_ge_6 hnz hr); omega
  }
  let Znz : Fin 11 → Prop := fun r => p r ⟨3, by omega⟩ ≠ 0
  have hZnz_ge8 : 8 ≤ cardFin 11 Znz := by
    let e3 : Fin 4 → F := fun a => if a.val = 3 then 1 else 0
    have h3le := C.cap8 e3 (by dsimp only [e3]; simp only [↓reduceIte]; exact Field.one_ne_zero)
    have hiff : ∀ r : Fin 11, (dotF e3 (p r) = 0) ↔ (p r ⟨3, by omega⟩ = 0) := by
      intro r; unfold dotF; rw [finSum_4]
      simp only [e3, ↓reduceIte, Nat.reduceEqDiff, Field.zero_mul, Field.zero_add, Field.one_mul]
    rw [cardFin_congr hiff] at h3le
    have hcomp := cardFin_add_compl 11 (fun r => p r ⟨3, by omega⟩ = 0)
    have hneg : cardFin 11 Znz = cardFin 11 (fun r => ¬ (p r ⟨3, by omega⟩ = 0)) := cardFin_congr (fun _ => Iff.rfl)
    omega
  obtain ⟨eZ, heZP, heZinj, _⟩ := cardFin_enum 11 Znz
  have hZ_span : ∀ c : Fin 4 → F,
      (∀ s : Fin (cardFin 11 Znz), finSum 4 (fun a => c a * p (eZ s) a) = 0) → ∀ a, c a = 0 := by
    intro c hc; apply Classical.byContradiction; intro hne
    have hex : ∃ a : Fin 4, c a ≠ 0 := by
      apply Classical.byContradiction; intro h; apply hne; intro a
      exact Classical.byContradiction (fun ha => h ⟨a, ha⟩)
    have hle5 := C.capAny c hex
    have hge8 : cardFin 11 Znz ≤ cardFin 11 (fun r => dotF c (p r) = 0) :=
      le_cardFin_of_inj (fun r => dotF c (p r) = 0) eZ hc heZinj
    omega
  obtain ⟨idxZ, f, hf_left_raw, hf_right_raw⟩ := exists_basis_and_dual (fun s => p (eZ s)) hZ_span
  let idx : Fin 4 → Fin 11 := fun m => eZ (idxZ m)
  have hf_left : ∀ i j : Fin 4, dotF (f i) (p (idx j)) = if i = j then 1 else 0 := hf_left_raw
  have hf_right : ∀ a b : Fin 4, finSum 4 (fun i => p (idx i) a * f i b) = if a = b then 1 else 0 := hf_right_raw
  have hidx_Z : ∀ m : Fin 4, Znz (idx m) := fun m => heZP (idxZ m)
  have hidx_inj : ∀ m1 m2 : Fin 4, idx m1 = idx m2 → m1 = m2 := basis_idx_inj hf_left
  have hex_i0 : ∃ i0 : Fin 4, f i0 ⟨3, by omega⟩ ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i : Fin 4, f i ⟨3, by omega⟩ = 0 := fun i => Classical.byContradiction (fun h => hnone ⟨i, h⟩)
    have hd := hf_right ⟨3, by omega⟩ ⟨3, by omega⟩; simp only [↓reduceIte] at hd
    rw [finSum_congr (fun i => by rw [hall i, Field.mul_zero]), finSum_const_zero] at hd
    exact Field.one_ne_zero hd.symm
  obtain ⟨i0, hfi0_3⟩ := hex_i0
  obtain ⟨k0, hfi0_k0, hfi0_other⟩ := d1112_supp1 C hidx_Z hf_left hf_right i0 hfi0_3
  let k1 : Fin 3 := if k0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk10 : k1 ≠ k0 := by
    intro h; have := congrArg Fin.val h; dsimp [k1] at this
    by_cases h0 : k0.val = 0 <;> simp [h0] at this <;> omega
  have hfi0_k1 : f i0 k1.castSucc = 0 := hfi0_other k1 hk10
  have hex_j1 : ∃ j1 : Fin 4, f j1 k1.castSucc ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i : Fin 4, f i k1.castSucc = 0 := fun i => Classical.byContradiction (fun h => hnone ⟨i, h⟩)
    have hd := hf_right k1.castSucc k1.castSucc; simp only [↓reduceIte] at hd
    rw [finSum_congr (fun i => by rw [hall i, Field.mul_zero]), finSum_const_zero] at hd
    exact Field.one_ne_zero hd.symm
  obtain ⟨j1, hfj1_k1⟩ := hex_j1
  have hj1_ne : j1 ≠ i0 := fun h => by subst h; exact hfj1_k1 hfi0_k1
  let inB : Fin 11 → Prop := fun r => ∃ m : Fin 4, idx m = r
  have hinB_eq4 : cardFin 11 inB = 4 := cardFin_inBasis idx hidx_inj
  let Srem : Fin 11 → Prop := fun y => ¬ inB y ∧ Znz y
  have hSrem_ge4 : 4 ≤ cardFin 11 Srem := by
    have hm := cardFin_mono (fun r (hz : Znz r) => by
      by_cases hb : inB r; exact Or.inl hb; exact Or.inr ⟨hb, hz⟩ : ∀ r, Znz r → inB r ∨ Srem r)
    have ho := cardFin_or_le 11 inB Srem
    omega
  let Ha : Fin 4 → F := fun a => f i0 ⟨3, by omega⟩ * f j1 a - f j1 ⟨3, by omega⟩ * f i0 a
  let Hb : Fin 4 → F := fun a => f i0 k0.castSucc * f j1 a - f j1 k0.castSucc * f i0 a
  have hHa_k1 : Ha k1.castSucc ≠ 0 := by
    dsimp only [Ha]; rw [hfi0_k1, Field.mul_zero, Field.sub_zero]
    exact Field.mul_ne_zero hfi0_3 hfj1_k1
  have hSrem_cover : ∀ y : Fin 11, Srem y →
      (¬ inB y ∧ dotF Ha (p y) = 0) ∨ (¬ inB y ∧ dotF Hb (p y) = 0) := by
    rintro y ⟨hnb, hyZ⟩
    have hα0 := d1112_fi_nz_rem C hf_left i0 hfi0_3 y hnb
    obtain ⟨hf'_left, hf'_right⟩ := dual_basis_swap hf_left hf_right i0 y hα0
    let α0 := dotF (f i0) (p y)
    let idx' : Fin 4 → Fin 11 := fun j => if j = i0 then y else idx j
    let f' : Fin 4 → Fin 4 → F := fun j a =>
      if j = i0 then Field.inv α0 * f i0 a else f j a - (dotF (f j) (p y) * Field.inv α0) * f i0 a
    have hidx'_Z : ∀ m : Fin 4, Znz (idx' m) := fun m => by
      dsimp only [idx']; by_cases hm : m = i0 <;> simp [hm, hyZ, hidx_Z]
    have hfj1'_eq : ∀ a : Fin 4, f' j1 a = f j1 a - (dotF (f j1) (p y) * Field.inv α0) * f i0 a := fun a => by
      dsimp only [f']; simp [hj1_ne]
    by_cases h3z : f' j1 ⟨3, by omega⟩ = 0
    · left; refine ⟨hnb, ?_⟩
      rw [hfj1'_eq] at h3z
      have hmul := congrArg (fun z => z * α0) h3z
      rw [Field.sub_mul, Field.zero_mul,
          show dotF (f j1) (p y) * Field.inv α0 * f i0 ⟨3, by omega⟩ * α0 =
               dotF (f j1) (p y) * (Field.inv α0 * α0) * f i0 ⟨3, by omega⟩ by ac_rfl,
          Field.inv_mul_cancel hα0, Field.mul_one] at hmul
      dsimp only [Ha]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left]
      have hswap : f i0 ⟨3, by omega⟩ * dotF (f j1) (p y) - f j1 ⟨3, by omega⟩ * α0 =
                   -(f j1 ⟨3, by omega⟩ * α0 - dotF (f j1) (p y) * f i0 ⟨3, by omega⟩) := by
        rw [Field.neg_sub]; congr 1 <;> ac_rfl
      change f i0 ⟨3, by omega⟩ * dotF (f j1) (p y) - f j1 ⟨3, by omega⟩ * α0 = 0
      rw [hswap, hmul, Field.neg_zero]
    · right; refine ⟨hnb, ?_⟩
      obtain ⟨k', _, hk'_other⟩ := d1112_supp1 C hidx'_Z hf'_left hf'_right j1 h3z
      have hfj1'_k1 : f' j1 k1.castSucc ≠ 0 := by
        rw [hfj1'_eq, hfi0_k1, Field.mul_zero, Field.sub_zero]; exact hfj1_k1
      have hk'_eq : k' = k1 := Classical.byContradiction (fun h => hfj1'_k1 (hk'_other k1 (Ne.symm h)))
      have hk0z : f' j1 k0.castSucc = 0 := hk'_other k0 (by rw [hk'_eq]; exact hk10.symm)
      rw [hfj1'_eq] at hk0z
      have hmul := congrArg (fun z => z * α0) hk0z
      rw [Field.sub_mul, Field.zero_mul,
          show dotF (f j1) (p y) * Field.inv α0 * f i0 k0.castSucc * α0 =
               dotF (f j1) (p y) * (Field.inv α0 * α0) * f i0 k0.castSucc by ac_rfl,
          Field.inv_mul_cancel hα0, Field.mul_one] at hmul
      dsimp only [Hb]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left]
      have hswap : f i0 k0.castSucc * dotF (f j1) (p y) - f j1 k0.castSucc * α0 =
                   -(f j1 k0.castSucc * α0 - dotF (f j1) (p y) * f i0 k0.castSucc) := by
        rw [Field.neg_sub]; congr 1 <;> ac_rfl
      change f i0 k0.castSucc * dotF (f j1) (p y) - f j1 k0.castSucc * α0 = 0
      rw [hswap, hmul, Field.neg_zero]
  obtain ⟨m1, m2, hm12, hm1i, hm1j, hm2i, hm2j⟩ := fin4_exists_two_other i0 j1 hj1_ne.symm
  have hHa_m1 : dotF Ha (p (idx m1)) = 0 := by
    dsimp only [Ha]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 m1, hf_left i0 m1]
    simp [Ne.symm hm1j, Ne.symm hm1i, Field.mul_zero, Field.sub_self]
  have hHa_m2 : dotF Ha (p (idx m2)) = 0 := by
    dsimp only [Ha]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 m2, hf_left i0 m2]
    simp [Ne.symm hm2j, Ne.symm hm2i, Field.mul_zero, Field.sub_self]
  have hHb_m1 : dotF Hb (p (idx m1)) = 0 := by
    dsimp only [Hb]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 m1, hf_left i0 m1]
    simp [Ne.symm hm1j, Ne.symm hm1i, Field.mul_zero, Field.sub_self]
  have hHb_m2 : dotF Hb (p (idx m2)) = 0 := by
    dsimp only [Hb]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 m2, hf_left i0 m2]
    simp [Ne.symm hm2j, Ne.symm hm2i, Field.mul_zero, Field.sub_self]
  let nA := cardFin 11 (fun r => ¬ inB r ∧ dotF Ha (p r) = 0)
  let nB := cardFin 11 (fun r => ¬ inB r ∧ dotF Hb (p r) = 0)
  have hcov_le : cardFin 11 Srem ≤ nA + nB :=
    Nat.le_trans (cardFin_mono hSrem_cover) (cardFin_or_le 11 _ _)
  by_cases hfj1_3 : f j1 ⟨3, by omega⟩ = 0
  · have hHa_i0 : dotF Ha (p (idx i0)) = 0 := by
      dsimp only [Ha]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 i0, hf_left i0 i0, hfj1_3]
      simp [hj1_ne, Field.mul_zero, Field.zero_mul, Field.sub_self]
    have hA_le2 : nA + 3 ≤ 5 :=
      cardFin_nonbasis_sub3 idx hidx_inj (fun r => dotF Ha (p r) = 0) m1 m2 i0 hm12 hm1i hm2i
        (C.capAny Ha ⟨k1.castSucc, hHa_k1⟩) hHa_m1 hHa_m2 hHa_i0
    by_cases hfj1_k0 : f j1 k0.castSucc = 0
    · have hleA : cardFin 11 Srem ≤ nA := by
        apply cardFin_mono; intro y hy
        rcases hSrem_cover y hy with h | ⟨hnb, hyB⟩
        · exact h
        · refine ⟨hnb, ?_⟩
          dsimp only [Ha, Hb] at hyB ⊢
          rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hfj1_k0, Field.zero_mul, Field.sub_zero] at hyB
          rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hfj1_3, Field.zero_mul, Field.sub_zero]
          rcases Field.mul_eq_zero hyB with h | h; exact absurd h hfi0_k0; rw [h, Field.mul_zero]
      omega
    · have hHb_3 : Hb ⟨3, by omega⟩ ≠ 0 := by
        dsimp only [Hb]; rw [hfj1_3, Field.mul_zero, Field.zero_sub]
        exact fun h => Field.mul_ne_zero hfj1_k0 hfi0_3 (Field.neg_eq_zero_iff.mp h)
      have hB_le1 : nB + 2 ≤ 3 :=
        cardFin_nonbasis_sub2 idx hidx_inj (fun r => dotF Hb (p r) = 0) m1 m2 hm12
          (C.cap8 Hb hHb_3) hHb_m1 hHb_m2
      omega
  · obtain ⟨kj, _, hkj_other⟩ := d1112_supp1 C hidx_Z hf_left hf_right j1 hfj1_3
    have hkj_eq : kj = k1 := Classical.byContradiction (fun h => hfj1_k1 (hkj_other k1 (Ne.symm h)))
    have hfj1_k0 : f j1 k0.castSucc = 0 := hkj_other k0 (by rw [hkj_eq]; exact hk10.symm)
    have hHb_3 : Hb ⟨3, by omega⟩ ≠ 0 := by
      dsimp only [Hb]; rw [hfj1_k0, Field.zero_mul, Field.sub_zero]
      exact Field.mul_ne_zero hfi0_k0 hfj1_3
    have hHb_i0 : dotF Hb (p (idx i0)) = 0 := by
      dsimp only [Hb]; rw [dotF_sub_left, dotF_scale_left, dotF_scale_left, hf_left j1 i0, hf_left i0 i0, hfj1_k0]
      simp [hj1_ne, Field.mul_zero, Field.zero_mul, Field.sub_self]
    have hB_le0 : nB + 3 ≤ 3 :=
      cardFin_nonbasis_sub3 idx hidx_inj (fun r => dotF Hb (p r) = 0) m1 m2 i0 hm12 hm1i hm2i
        (C.cap8 Hb hHb_3) hHb_m1 hHb_m2 hHb_i0
    have hA_le3 : nA + 2 ≤ 5 :=
      cardFin_nonbasis_sub2 idx hidx_inj (fun r => dotF Ha (p r) = 0) m1 m2 hm12
        (C.capAny Ha ⟨k1.castSucc, hHa_k1⟩) hHa_m1 hHa_m2
    omega

/-- **Exact Rational Tensor & Waring Rank of `D_{1, 1, 1, 2}` (`monomial_1112_exact_rank_qrat`):**
Over `QRat`, `R_{QRat}(D_{1, 1, 1, 2}) = R^{sym}_{QRat}(D_{1, 1, 1, 2}) = 12`. -/
theorem monomial_1112_exact_rank_qrat :
    HasSymRank (monomialTensor (F := QRat) (d := 5) (exp4 1 1 1 2)) 12 ∧
    ∀ R, HasTensorRank (monomialTensor (F := QRat) (d := 5) (exp4 1 1 1 2)) R → 12 ≤ R := by
  have hub := monomial_waring_ub_qrat (k := 3) (exp3 1 1 2) (fun i => by
    rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => simp [exp3])
  have hprod : finProdNat 3 (fun i : Fin 3 => exp3 1 1 2 i + 1) = 12 := by simp [finProdNat, exp3]
  have hd : 1 + finSumNat 3 (exp3 1 1 2) = 5 := by simp [finSumNat, exp3]
  have he : consExp 1 (exp3 1 1 2) = exp4 1 1 1 2 := by
    funext i; rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 | 3 => simp [consExp, exp3, exp4]
  rw [hprod, he] at hub
  have hub5 : HasSymRank (monomialTensor (F := QRat) (d := 5) (exp4 1 1 1 2)) 12 := by
    rw [hd] at hub; exact hub
  exact ⟨hub5, fun _ hR =>
    monomial_1112_rank_lb (QRat.charZero 2 (by omega)) (QRat.charZero 3 (by omega)) hR⟩

end Monomial1112

end MonomialRank
