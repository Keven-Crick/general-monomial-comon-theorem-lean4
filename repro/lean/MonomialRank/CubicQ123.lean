import MonomialRank.Field

/-!
# Polynomial Vandermonde & Cubic Differential Calculus for `Q123`

Pure-`Init` Lean `4.37.0` algebraic engine for `MonomialRank` (`D_{1,2,3}` rank `12`):
- Degree-1, degree-2, and degree-3 Vandermonde root-vanishing lemmas over any field `F`
  (`poly1_zero_of_two_roots`, `poly2_zero_of_three_roots`, `poly3_zero_of_four_roots`).
- Exact 6-coordinate cubic `Q123v c = 3 c₂ c₄² - 2 c₅ (c₂ c₃ + c₁ c₄)`,
  gradient `gradQ123`, polarized Hessian `HQ123`, exact Taylor expansions (`Q123v_taylor`,
  `gradQ123_taylor`), Euler identity (`gradQ123_euler`), polarization symmetry (`HQ123_dot_right`),
  singular-locus theorem (`gradQ123_zero_imp_c4_zero`: `gradQ123 c = 0 ⇒ c₄ = 0` for `char ∉ {2, 3}`),
  and linear shift formulas along `h*` (`Q123v_shift_h2`, `Q123v_shift_h13`).
-/

namespace MonomialRank

section PolyVandermonde

variable {F : Type} [Field F]

theorem poly1_zero_of_two_roots {a0 a1 t0 t1 : F} (hne : t0 ≠ t1)
    (h0 : a0 + a1 * t0 = 0) (h1 : a0 + a1 * t1 = 0) :
    a0 = 0 ∧ a1 = 0 := by
  have hsub : a1 * (t1 - t0) = 0 := by
    have hs : (a0 + a1 * t1) - (a0 + a1 * t0) = 0 := by rw [h1, h0, Field.sub_self]
    rw [Field.sub_eq_add_neg, Field.neg_add] at hs
    have hgrp : a0 + a1 * t1 + (-a0 + -(a1 * t0)) = (a0 + -a0) + (a1 * t1 + -(a1 * t0)) := by ac_rfl
    rw [hgrp, Field.add_neg_cancel, Field.zero_add, ← Field.sub_eq_add_neg, ← Field.mul_sub] at hs
    exact hs
  have htd : t1 - t0 ≠ 0 := fun h => hne (Field.eq_of_sub_eq_zero h).symm
  have ha1 : a1 = 0 := by rcases Field.mul_eq_zero hsub with h | h; exact h; exact absurd h htd
  have ha0 : a0 = 0 := by rw [ha1, Field.zero_mul, Field.add_zero] at h0; exact h0
  exact ⟨ha0, ha1⟩

theorem poly2_zero_of_three_roots {a0 a1 a2 t0 t1 t2 : F}
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (hz0 : a0 + a1 * t0 + a2 * (t0 * t0) = 0)
    (hz1 : a0 + a1 * t1 + a2 * (t1 * t1) = 0)
    (hz2 : a0 + a1 * t2 + a2 * (t2 * t2) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have hstep : ∀ {t : F}, t0 ≠ t → a0 + a1 * t + a2 * (t * t) = 0 →
      (a1 + a2 * t0) + a2 * t = 0 := by
    intro t hne hzt
    have hs : (a0 + a1 * t + a2 * (t * t)) - (a0 + a1 * t0 + a2 * (t0 * t0)) = 0 := by
      rw [hzt, hz0, Field.sub_self]
    have hfac : ((a1 + a2 * t0) + a2 * t) * (t - t0) =
                (a0 + a1 * t + a2 * (t * t)) - (a0 + a1 * t0 + a2 * (t0 * t0)) := by
      simp only [Field.sub_eq_add_neg, Field.right_distrib, Field.left_distrib, Field.mul_neg, Field.neg_add]
      have h1 : a1 * t + a2 * t0 * t + a2 * t * t + (-(a1 * t0) + -(a2 * t0 * t0) + -(a2 * t * t0)) =
                (a1 * t + a2 * (t * t)) + (-(a1 * t0) + -(a2 * (t0 * t0))) + (a2 * t0 * t + -(a2 * t * t0)) := by
        have hm1 : a2 * t * t = a2 * (t * t) := Field.mul_assoc a2 t t
        have hm2 : a2 * t0 * t0 = a2 * (t0 * t0) := Field.mul_assoc a2 t0 t0
        rw [hm1, hm2]; ac_rfl
      rw [h1, show a2 * t * t0 = a2 * t0 * t by ac_rfl, Field.add_neg_cancel, Field.add_zero]
      have h2 : a0 + a1 * t + a2 * (t * t) + (-a0 + -(a1 * t0) + -(a2 * (t0 * t0))) =
                (a0 + -a0) + ((a1 * t + a2 * (t * t)) + (-(a1 * t0) + -(a2 * (t0 * t0)))) := by ac_rfl
      rw [h2, Field.add_neg_cancel, Field.zero_add]
    rw [← hfac] at hs
    have htd : t - t0 ≠ 0 := fun h => hne (Field.eq_of_sub_eq_zero h).symm
    rcases Field.mul_eq_zero hs with h | h; exact h; exact absurd h htd
  have ⟨hb0, ha2⟩ := poly1_zero_of_two_roots h12 (hstep h01 hz1) (hstep h02 hz2)
  have ha1 : a1 = 0 := by rw [ha2, Field.zero_mul, Field.add_zero] at hb0; exact hb0
  have ha0 : a0 = 0 := by rw [ha1, ha2, Field.zero_mul, Field.zero_mul, Field.add_zero, Field.add_zero] at hz0; exact hz0
  exact ⟨ha0, ha1, ha2⟩

theorem poly3_zero_of_four_roots {a0 a1 a2 a3 t0 t1 t2 t3 : F}
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hz0 : a0 + a1 * t0 + a2 * (t0 * t0) + a3 * (t0 * t0 * t0) = 0)
    (hz1 : a0 + a1 * t1 + a2 * (t1 * t1) + a3 * (t1 * t1 * t1) = 0)
    (hz2 : a0 + a1 * t2 + a2 * (t2 * t2) + a3 * (t2 * t2 * t2) = 0)
    (hz3 : a0 + a1 * t3 + a2 * (t3 * t3) + a3 * (t3 * t3 * t3) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hstep : ∀ {t : F}, t0 ≠ t → a0 + a1 * t + a2 * (t * t) + a3 * (t * t * t) = 0 →
      (a1 + a2 * t0 + a3 * (t0 * t0)) + (a2 + a3 * t0) * t + a3 * (t * t) = 0 := by
    intro t hne hzt
    have hs : (a0 + a1 * t + a2 * (t * t) + a3 * (t * t * t)) -
              (a0 + a1 * t0 + a2 * (t0 * t0) + a3 * (t0 * t0 * t0)) = 0 := by
      rw [hzt, hz0, Field.sub_self]
    have hfac : ((a1 + a2 * t0 + a3 * (t0 * t0)) + (a2 + a3 * t0) * t + a3 * (t * t)) * (t - t0) =
                (a0 + a1 * t + a2 * (t * t) + a3 * (t * t * t)) -
                (a0 + a1 * t0 + a2 * (t0 * t0) + a3 * (t0 * t0 * t0)) := by
      have hL : ((a1 + a2 * t0 + a3 * (t0 * t0)) + (a2 + a3 * t0) * t + a3 * (t * t)) * (t - t0) =
                (a1 * t + a2 * (t * t) + a3 * (t * t * t)) -
                (a1 * t0 + a2 * (t0 * t0) + a3 * (t0 * t0 * t0)) := by
        simp only [Field.sub_eq_add_neg, Field.right_distrib, Field.left_distrib, Field.mul_neg, Field.neg_add]
        have hm1 : a2 * t * t = a2 * (t * t) := Field.mul_assoc _ _ _
        have hm2 : a3 * (t * t) * t = a3 * (t * t * t) := by ac_rfl
        have hm3 : a2 * t0 * t0 = a2 * (t0 * t0) := Field.mul_assoc _ _ _
        have hm4 : a3 * (t0 * t0) * t0 = a3 * (t0 * t0 * t0) := by ac_rfl
        have hm5 : a2 * t * t0 = a2 * t0 * t := by ac_rfl
        have hm6 : a3 * t0 * t * t0 = a3 * (t0 * t0) * t := by ac_rfl
        have hm7 : a3 * (t * t) * t0 = a3 * t0 * t * t := by ac_rfl
        rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
        have hrearr :
            a1 * t + a2 * t0 * t + a3 * (t0 * t0) * t + (a2 * (t * t) + a3 * t0 * t * t) + a3 * (t * t * t) +
            (-(a1 * t0) + -(a2 * (t0 * t0)) + -(a3 * (t0 * t0 * t0)) + (-(a2 * t0 * t) + -(a3 * (t0 * t0) * t)) + -(a3 * t0 * t * t)) =
            (a1 * t + a2 * (t * t) + a3 * (t * t * t)) + (-(a1 * t0) + -(a2 * (t0 * t0)) + -(a3 * (t0 * t0 * t0))) +
            (a2 * t0 * t + -(a2 * t0 * t)) + (a3 * (t0 * t0) * t + -(a3 * (t0 * t0) * t)) + (a3 * t0 * t * t + -(a3 * t0 * t * t)) := by
          ac_rfl
        rw [hrearr, Field.add_neg_cancel, Field.add_neg_cancel, Field.add_neg_cancel,
            Field.add_zero, Field.add_zero, Field.add_zero]
      rw [hL, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_add, Field.neg_add, Field.neg_add,
          Field.neg_add, Field.neg_add]
      have h0 : a0 + a1 * t + a2 * (t * t) + a3 * (t * t * t) +
                (-a0 + -(a1 * t0) + -(a2 * (t0 * t0)) + -(a3 * (t0 * t0 * t0))) =
                (a0 + -a0) + (a1 * t + a2 * (t * t) + a3 * (t * t * t) +
                (-(a1 * t0) + -(a2 * (t0 * t0)) + -(a3 * (t0 * t0 * t0)))) := by ac_rfl
      rw [h0, Field.add_neg_cancel, Field.zero_add]
    rw [← hfac] at hs
    have htd : t - t0 ≠ 0 := fun h => hne (Field.eq_of_sub_eq_zero h).symm
    rcases Field.mul_eq_zero hs with h | h; exact h; exact absurd h htd
  have ⟨hb0, hb1, ha3⟩ := poly2_zero_of_three_roots h12 h13 h23
    (hstep h01 hz1) (hstep h02 hz2) (hstep h03 hz3)
  have ha2 : a2 = 0 := by rw [ha3, Field.zero_mul, Field.add_zero] at hb1; exact hb1
  have ha1 : a1 = 0 := by rw [ha2, ha3, Field.zero_mul, Field.zero_mul, Field.add_zero, Field.add_zero] at hb0; exact hb0
  have ha0 : a0 = 0 := by
    rw [ha1, ha2, ha3, Field.zero_mul, Field.zero_mul, Field.zero_mul,
        Field.add_zero, Field.add_zero, Field.add_zero] at hz0
    exact hz0
  exact ⟨ha0, ha1, ha2, ha3⟩

end PolyVandermonde

/-! ## Cubic Invariant `Q123v`, Gradient `gradQ123`, Polarized Hessian `HQ123`, Taylor & Singular Locus -/

section CubicCalculus

variable {F : Type} [Field F]

def dot6 (a b : Fin 6 → F) : F :=
  finSum 6 (fun k => a k * b k)

private theorem finSum6_expand (f : Fin 6 → F) :
    finSum 6 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
                 f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  simp only [finSum, Field.zero_add]; rfl

def Q123v (c : Fin 6 → F) : F :=
  Field.ofNat 3 * c ⟨2, by omega⟩ * c ⟨4, by omega⟩ * c ⟨4, by omega⟩ -
  Field.ofNat 2 * c ⟨5, by omega⟩ * (c ⟨2, by omega⟩ * c ⟨3, by omega⟩ + c ⟨1, by omega⟩ * c ⟨4, by omega⟩)

def gradQ123 (c : Fin 6 → F) : Fin 6 → F := fun k =>
  match k.val with
  | 1 => -(Field.ofNat 2 * c ⟨4, by omega⟩ * c ⟨5, by omega⟩)
  | 2 => Field.ofNat 3 * c ⟨4, by omega⟩ * c ⟨4, by omega⟩ - Field.ofNat 2 * c ⟨3, by omega⟩ * c ⟨5, by omega⟩
  | 3 => -(Field.ofNat 2 * c ⟨2, by omega⟩ * c ⟨5, by omega⟩)
  | 4 => Field.ofNat 6 * c ⟨2, by omega⟩ * c ⟨4, by omega⟩ - Field.ofNat 2 * c ⟨1, by omega⟩ * c ⟨5, by omega⟩
  | 5 => -(Field.ofNat 2 * (c ⟨2, by omega⟩ * c ⟨3, by omega⟩ + c ⟨1, by omega⟩ * c ⟨4, by omega⟩))
  | _ => 0

def HQ123 (a b : Fin 6 → F) : Fin 6 → F := fun k =>
  match k.val with
  | 1 => -(Field.ofNat 2 * (a ⟨4, by omega⟩ * b ⟨5, by omega⟩ + b ⟨4, by omega⟩ * a ⟨5, by omega⟩))
  | 2 => Field.ofNat 6 * a ⟨4, by omega⟩ * b ⟨4, by omega⟩ -
         Field.ofNat 2 * (a ⟨3, by omega⟩ * b ⟨5, by omega⟩ + b ⟨3, by omega⟩ * a ⟨5, by omega⟩)
  | 3 => -(Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨5, by omega⟩ + b ⟨2, by omega⟩ * a ⟨5, by omega⟩))
  | 4 => Field.ofNat 6 * (a ⟨2, by omega⟩ * b ⟨4, by omega⟩ + b ⟨2, by omega⟩ * a ⟨4, by omega⟩) -
         Field.ofNat 2 * (a ⟨1, by omega⟩ * b ⟨5, by omega⟩ + b ⟨1, by omega⟩ * a ⟨5, by omega⟩)
  | 5 => -(Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨3, by omega⟩ + b ⟨2, by omega⟩ * a ⟨3, by omega⟩ +
                            a ⟨1, by omega⟩ * b ⟨4, by omega⟩ + b ⟨1, by omega⟩ * a ⟨4, by omega⟩))
  | _ => 0

private theorem ofNat6_eq : Field.ofNat (F := F) 6 = Field.ofNat 3 * Field.ofNat 2 := by
  rw [← Field.ofNat_mul]

private theorem ofNat6_eq_add : Field.ofNat (F := F) 6 = Field.ofNat 3 + Field.ofNat 3 := by
  rw [ofNat6_eq, Field.mul_comm, Field.two_mul_eq_add]

private theorem ofNat3_eq_add21 : Field.ofNat (F := F) 3 = Field.ofNat 2 + 1 := rfl

private theorem ofNat3_eq_111 : Field.ofNat (F := F) 3 = (1 + 1) + 1 := by
  simp [Field.ofNat, Field.zero_add]

/-- **Singular-Locus Theorem (`gradQ123_zero_imp_c4_zero`):**
Over EVERY field `F` with `char ∉ {2, 3}`, `gradQ123 c = 0 ⇒ c₄ = 0`! -/
theorem gradQ123_zero_imp_c4_zero (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    (c : Fin 6 → F) (hg : ∀ k : Fin 6, gradQ123 c k = 0) :
    c ⟨4, by omega⟩ = 0 := by
  have g1 := hg ⟨1, by omega⟩
  simp only [gradQ123] at g1
  rw [Field.neg_eq_zero_iff] at g1
  rcases Field.mul_eq_zero g1 with h24 | hc5
  · rcases Field.mul_eq_zero h24 with hz2 | hc4
    · exact absurd hz2 h2
    · exact hc4
  · have g2 := hg ⟨2, by omega⟩
    simp only [gradQ123] at g2
    rw [hc5, Field.mul_zero, Field.sub_zero] at g2
    rcases Field.mul_eq_zero g2 with h34 | hc4
    · rcases Field.mul_eq_zero h34 with hz3 | hc4
      · exact absurd hz3 h3
      · exact hc4
    · exact hc4

/-- **Euler Identity (`gradQ123_euler`):** `dot6 (gradQ123 a) a = 3 * Q123v a`. -/
theorem gradQ123_euler (a : Fin 6 → F) :
    dot6 (gradQ123 a) a = Field.ofNat 3 * Q123v a := by
  unfold dot6 Q123v
  rw [finSum6_expand]
  dsimp only [gradQ123]
  let a1 := a ⟨1, by omega⟩; let a2 := a ⟨2, by omega⟩; let a3 := a ⟨3, by omega⟩
  let a4 := a ⟨4, by omega⟩; let a5 := a ⟨5, by omega⟩
  change 0 * a ⟨0, by omega⟩ + -(Field.ofNat 2 * a4 * a5) * a1 +
         (Field.ofNat 3 * a4 * a4 - Field.ofNat 2 * a3 * a5) * a2 +
         -(Field.ofNat 2 * a2 * a5) * a3 +
         (Field.ofNat 6 * a2 * a4 - Field.ofNat 2 * a1 * a5) * a4 +
         -(Field.ofNat 2 * (a2 * a3 + a1 * a4)) * a5 =
         Field.ofNat 3 * (Field.ofNat 3 * a2 * a4 * a4 - Field.ofNat 2 * a5 * (a2 * a3 + a1 * a4))
  rw [Field.zero_mul, Field.zero_add, Field.neg_mul, Field.neg_mul, Field.neg_mul,
      Field.sub_mul, Field.sub_mul, Field.left_distrib, Field.right_distrib,
      Field.mul_sub, Field.left_distrib, Field.left_distrib,
      Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_add, Field.neg_add]
  -- Match the `a2 * a4 * a4` terms (`3 + 6 = 9 = 3 * 3`) and the `-2 * a2 * a3 * a5` (`1+1+1 = 3`) and `-2 * a1 * a4 * a5` (`1+1+1 = 3`)!
  have hpos : Field.ofNat 3 * a4 * a4 * a2 + Field.ofNat 6 * a2 * a4 * a4 =
              Field.ofNat 3 * (Field.ofNat 3 * a2 * a4 * a4) := by
    rw [ofNat6_eq_add, ofNat3_eq_111]
    simp only [Field.right_distrib, Field.left_distrib, Field.one_mul]
    have h1 : a4 * a4 * a2 = a2 * a4 * a4 := by ac_rfl
    rw [h1]; ac_rfl
  have hn1 : Field.ofNat 2 * a3 * a5 * a2 + Field.ofNat 2 * a2 * a5 * a3 + Field.ofNat 2 * (a2 * a3) * a5 =
             Field.ofNat 3 * (Field.ofNat 2 * a5 * (a2 * a3)) := by
    rw [ofNat3_eq_111]; simp only [Field.right_distrib, Field.one_mul]
    have e1 : Field.ofNat 2 * a3 * a5 * a2 = Field.ofNat 2 * a5 * (a2 * a3) := by ac_rfl
    have e2 : Field.ofNat 2 * a2 * a5 * a3 = Field.ofNat 2 * a5 * (a2 * a3) := by ac_rfl
    have e3 : Field.ofNat 2 * (a2 * a3) * a5 = Field.ofNat 2 * a5 * (a2 * a3) := by ac_rfl
    rw [e1, e2, e3]
  have hn2 : Field.ofNat 2 * a4 * a5 * a1 + Field.ofNat 2 * a1 * a5 * a4 + Field.ofNat 2 * (a1 * a4) * a5 =
             Field.ofNat 3 * (Field.ofNat 2 * a5 * (a1 * a4)) := by
    rw [ofNat3_eq_111]; simp only [Field.right_distrib, Field.one_mul]
    have e1 : Field.ofNat 2 * a4 * a5 * a1 = Field.ofNat 2 * a5 * (a1 * a4) := by ac_rfl
    have e2 : Field.ofNat 2 * a1 * a5 * a4 = Field.ofNat 2 * a5 * (a1 * a4) := by ac_rfl
    have e3 : Field.ofNat 2 * (a1 * a4) * a5 = Field.ofNat 2 * a5 * (a1 * a4) := by ac_rfl
    rw [e1, e2, e3]
  have hrearr :
      -(Field.ofNat 2 * a4 * a5 * a1) +
      (Field.ofNat 3 * a4 * a4 * a2 + -(Field.ofNat 2 * a3 * a5 * a2)) +
      -(Field.ofNat 2 * a2 * a5 * a3) +
      (Field.ofNat 6 * a2 * a4 * a4 + -(Field.ofNat 2 * a1 * a5 * a4)) +
      (-(Field.ofNat 2 * (a2 * a3) * a5) + -(Field.ofNat 2 * (a1 * a4) * a5)) =
      (Field.ofNat 3 * a4 * a4 * a2 + Field.ofNat 6 * a2 * a4 * a4) +
      (-(Field.ofNat 2 * a3 * a5 * a2 + Field.ofNat 2 * a2 * a5 * a3 + Field.ofNat 2 * (a2 * a3) * a5) +
       -(Field.ofNat 2 * a4 * a5 * a1 + Field.ofNat 2 * a1 * a5 * a4 + Field.ofNat 2 * (a1 * a4) * a5)) := by
    rw [Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add]; ac_rfl
  rw [hrearr, hpos, hn1, hn2]

/-- **Polarization Symmetry (`HQ123_dot_right`):** `dot6 (HQ123 a b) b = 2 * dot6 (gradQ123 b) a`. -/
theorem HQ123_dot_right (a b : Fin 6 → F) :
    dot6 (HQ123 a b) b = Field.ofNat 2 * dot6 (gradQ123 b) a := by
  unfold dot6
  rw [finSum6_expand, finSum6_expand]
  dsimp only [HQ123, gradQ123]
  let a1 := a ⟨1, by omega⟩; let a2 := a ⟨2, by omega⟩; let a3 := a ⟨3, by omega⟩
  let a4 := a ⟨4, by omega⟩; let a5 := a ⟨5, by omega⟩
  let b1 := b ⟨1, by omega⟩; let b2 := b ⟨2, by omega⟩; let b3 := b ⟨3, by omega⟩
  let b4 := b ⟨4, by omega⟩; let b5 := b ⟨5, by omega⟩
  change 0 * b ⟨0, by omega⟩ +
         -(Field.ofNat 2 * (a4 * b5 + b4 * a5)) * b1 +
         (Field.ofNat 6 * a4 * b4 - Field.ofNat 2 * (a3 * b5 + b3 * a5)) * b2 +
         -(Field.ofNat 2 * (a2 * b5 + b2 * a5)) * b3 +
         (Field.ofNat 6 * (a2 * b4 + b2 * a4) - Field.ofNat 2 * (a1 * b5 + b1 * a5)) * b4 +
         -(Field.ofNat 2 * (a2 * b3 + b2 * a3 + a1 * b4 + b1 * a4)) * b5 =
         Field.ofNat 2 * (0 * a ⟨0, by omega⟩ +
           -(Field.ofNat 2 * b4 * b5) * a1 +
           (Field.ofNat 3 * b4 * b4 - Field.ofNat 2 * b3 * b5) * a2 +
           -(Field.ofNat 2 * b2 * b5) * a3 +
           (Field.ofNat 6 * b2 * b4 - Field.ofNat 2 * b1 * b5) * a4 +
           -(Field.ofNat 2 * (b2 * b3 + b1 * b4)) * a5)
  rw [Field.zero_mul, Field.zero_add, Field.zero_mul, Field.zero_add]
  -- Expand both sides into sums of signed monomials!
  have hL :
      -(Field.ofNat 2 * (a4 * b5 + b4 * a5)) * b1 +
      (Field.ofNat 6 * a4 * b4 - Field.ofNat 2 * (a3 * b5 + b3 * a5)) * b2 +
      -(Field.ofNat 2 * (a2 * b5 + b2 * a5)) * b3 +
      (Field.ofNat 6 * (a2 * b4 + b2 * a4) - Field.ofNat 2 * (a1 * b5 + b1 * a5)) * b4 +
      -(Field.ofNat 2 * (a2 * b3 + b2 * a3 + a1 * b4 + b1 * a4)) * b5 =
      (Field.ofNat 6 * a2 * b4 * b4 + (Field.ofNat 6 * a4 * b2 * b4 + Field.ofNat 6 * a4 * b2 * b4)) +
      (-(Field.ofNat 2 * a1 * b4 * b5 + Field.ofNat 2 * a1 * b4 * b5) +
       -(Field.ofNat 2 * a2 * b3 * b5 + Field.ofNat 2 * a2 * b3 * b5) +
       -(Field.ofNat 2 * a3 * b2 * b5 + Field.ofNat 2 * a3 * b2 * b5) +
       -(Field.ofNat 2 * a4 * b1 * b5 + Field.ofNat 2 * a4 * b1 * b5) +
       -(Field.ofNat 2 * a5 * b2 * b3 + Field.ofNat 2 * a5 * b2 * b3) +
       -(Field.ofNat 2 * a5 * b1 * b4 + Field.ofNat 2 * a5 * b1 * b4)) := by
    rw [Field.neg_mul, Field.neg_mul, Field.neg_mul, Field.sub_mul, Field.sub_mul,
        Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib,
        Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib,
        Field.right_distrib, Field.right_distrib, Field.right_distrib, Field.right_distrib,
        Field.right_distrib, Field.right_distrib, Field.right_distrib, Field.right_distrib,
        Field.sub_eq_add_neg, Field.sub_eq_add_neg,
        Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add,
        Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add,
        Field.neg_add, Field.neg_add, Field.neg_add]
    have t1 : Field.ofNat 2 * (a4 * b5) * b1 = Field.ofNat 2 * a4 * b1 * b5 := by ac_rfl
    have t2 : Field.ofNat 2 * (b4 * a5) * b1 = Field.ofNat 2 * a5 * b1 * b4 := by ac_rfl
    have t3 : Field.ofNat 6 * a4 * b4 * b2 = Field.ofNat 6 * a4 * b2 * b4 := by ac_rfl
    have t4 : Field.ofNat 2 * (a3 * b5) * b2 = Field.ofNat 2 * a3 * b2 * b5 := by ac_rfl
    have t5 : Field.ofNat 2 * (b3 * a5) * b2 = Field.ofNat 2 * a5 * b2 * b3 := by ac_rfl
    have t6 : Field.ofNat 2 * (a2 * b5) * b3 = Field.ofNat 2 * a2 * b3 * b5 := by ac_rfl
    have t7 : Field.ofNat 2 * (b2 * a5) * b3 = Field.ofNat 2 * a5 * b2 * b3 := by ac_rfl
    have t8 : Field.ofNat 6 * (a2 * b4) * b4 = Field.ofNat 6 * a2 * b4 * b4 := by ac_rfl
    have t9 : Field.ofNat 6 * (b2 * a4) * b4 = Field.ofNat 6 * a4 * b2 * b4 := by ac_rfl
    have t10 : Field.ofNat 2 * (a1 * b5) * b4 = Field.ofNat 2 * a1 * b4 * b5 := by ac_rfl
    have t11 : Field.ofNat 2 * (b1 * a5) * b4 = Field.ofNat 2 * a5 * b1 * b4 := by ac_rfl
    have t12 : Field.ofNat 2 * (a2 * b3) * b5 = Field.ofNat 2 * a2 * b3 * b5 := by ac_rfl
    have t13 : Field.ofNat 2 * (b2 * a3) * b5 = Field.ofNat 2 * a3 * b2 * b5 := by ac_rfl
    have t14 : Field.ofNat 2 * (a1 * b4) * b5 = Field.ofNat 2 * a1 * b4 * b5 := by ac_rfl
    have t15 : Field.ofNat 2 * (b1 * a4) * b5 = Field.ofNat 2 * a4 * b1 * b5 := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
    ac_rfl
  have hR :
      Field.ofNat 2 * (
        -(Field.ofNat 2 * b4 * b5) * a1 +
        (Field.ofNat 3 * b4 * b4 - Field.ofNat 2 * b3 * b5) * a2 +
        -(Field.ofNat 2 * b2 * b5) * a3 +
        (Field.ofNat 6 * b2 * b4 - Field.ofNat 2 * b1 * b5) * a4 +
        -(Field.ofNat 2 * (b2 * b3 + b1 * b4)) * a5) =
      (Field.ofNat 6 * a2 * b4 * b4 + (Field.ofNat 6 * a4 * b2 * b4 + Field.ofNat 6 * a4 * b2 * b4)) +
      (-(Field.ofNat 2 * a1 * b4 * b5 + Field.ofNat 2 * a1 * b4 * b5) +
       -(Field.ofNat 2 * a2 * b3 * b5 + Field.ofNat 2 * a2 * b3 * b5) +
       -(Field.ofNat 2 * a3 * b2 * b5 + Field.ofNat 2 * a3 * b2 * b5) +
       -(Field.ofNat 2 * a4 * b1 * b5 + Field.ofNat 2 * a4 * b1 * b5) +
       -(Field.ofNat 2 * a5 * b2 * b3 + Field.ofNat 2 * a5 * b2 * b3) +
       -(Field.ofNat 2 * a5 * b1 * b4 + Field.ofNat 2 * a5 * b1 * b4)) := by
    rw [Field.two_mul_eq_add]
    rw [Field.neg_mul, Field.neg_mul, Field.neg_mul, Field.sub_mul, Field.sub_mul,
        Field.left_distrib, Field.right_distrib, Field.sub_eq_add_neg, Field.sub_eq_add_neg,
        Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_add]
    have s1 : Field.ofNat 2 * b4 * b5 * a1 = Field.ofNat 2 * a1 * b4 * b5 := by ac_rfl
    have s2 : Field.ofNat 3 * b4 * b4 * a2 = Field.ofNat 3 * a2 * b4 * b4 := by ac_rfl
    have s3 : Field.ofNat 2 * b3 * b5 * a2 = Field.ofNat 2 * a2 * b3 * b5 := by ac_rfl
    have s4 : Field.ofNat 2 * b2 * b5 * a3 = Field.ofNat 2 * a3 * b2 * b5 := by ac_rfl
    have s5 : Field.ofNat 6 * b2 * b4 * a4 = Field.ofNat 6 * a4 * b2 * b4 := by ac_rfl
    have s6 : Field.ofNat 2 * b1 * b5 * a4 = Field.ofNat 2 * a4 * b1 * b5 := by ac_rfl
    have s7 : Field.ofNat 2 * (b2 * b3) * a5 = Field.ofNat 2 * a5 * b2 * b3 := by ac_rfl
    have s8 : Field.ofNat 2 * (b1 * b4) * a5 = Field.ofNat 2 * a5 * b1 * b4 := by ac_rfl
    have s6a : Field.ofNat 6 * a2 * b4 * b4 = Field.ofNat 3 * a2 * b4 * b4 + Field.ofNat 3 * a2 * b4 * b4 := by
      rw [ofNat6_eq_add, Field.right_distrib, Field.right_distrib, Field.right_distrib]
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s6a]; ac_rfl
  rw [hL, hR]

/-- **Exact Cubic Taylor Expansion (`Q123v_taylor`):**
`Q123v (a + t • b) = Q123v a + dot6 (gradQ123 a) b * t + dot6 (gradQ123 b) a * t² + Q123v b * t³`. -/
theorem Q123v_taylor (a b : Fin 6 → F) (t : F) :
    Q123v (fun k => a k + t * b k) =
      Q123v a + dot6 (gradQ123 a) b * t + dot6 (gradQ123 b) a * (t * t) + Q123v b * (t * t * t) := by
  unfold Q123v dot6
  rw [finSum6_expand, finSum6_expand]
  dsimp only [gradQ123]
  let a1 := a ⟨1, by omega⟩; let a2 := a ⟨2, by omega⟩; let a3 := a ⟨3, by omega⟩
  let a4 := a ⟨4, by omega⟩; let a5 := a ⟨5, by omega⟩
  let b1 := b ⟨1, by omega⟩; let b2 := b ⟨2, by omega⟩; let b3 := b ⟨3, by omega⟩
  let b4 := b ⟨4, by omega⟩; let b5 := b ⟨5, by omega⟩
  -- Split `Q123v` into its two parts: `P1 := 3 * c2 * c4 * c4` and `P2 := -(2 * c5 * (c2 * c3 + c1 * c4))`!
  have hP1 : Field.ofNat 3 * (a2 + t * b2) * (a4 + t * b4) * (a4 + t * b4) =
      Field.ofNat 3 * a2 * a4 * a4 +
      (Field.ofNat 3 * a4 * a4 * b2 + Field.ofNat 6 * a2 * a4 * b4) * t +
      (Field.ofNat 3 * b4 * b4 * a2 + Field.ofNat 6 * b2 * b4 * a4) * (t * t) +
      Field.ofNat 3 * b2 * b4 * b4 * (t * t * t) := by
    rw [ofNat6_eq_add]
    simp only [Field.left_distrib, Field.right_distrib]
    have e1 : Field.ofNat 3 * a2 * (t * b4) * a4 = Field.ofNat 3 * a2 * a4 * b4 * t := by ac_rfl
    have e2 : Field.ofNat 3 * a2 * a4 * (t * b4) = Field.ofNat 3 * a2 * a4 * b4 * t := by ac_rfl
    have e3 : Field.ofNat 3 * (t * b2) * a4 * a4 = Field.ofNat 3 * a4 * a4 * b2 * t := by ac_rfl
    have e4 : Field.ofNat 3 * a2 * (t * b4) * (t * b4) = Field.ofNat 3 * b4 * b4 * a2 * (t * t) := by ac_rfl
    have e5 : Field.ofNat 3 * (t * b2) * a4 * (t * b4) = Field.ofNat 3 * b2 * b4 * a4 * (t * t) := by ac_rfl
    have e6 : Field.ofNat 3 * (t * b2) * (t * b4) * a4 = Field.ofNat 3 * b2 * b4 * a4 * (t * t) := by ac_rfl
    have e7 : Field.ofNat 3 * (t * b2) * (t * b4) * (t * b4) = Field.ofNat 3 * b2 * b4 * b4 * (t * t * t) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7]; ac_rfl
  have hP2_term : ∀ (x1 y1 x2 y2 x3 y3 : F),
      (x1 + t * y1) * ((x2 + t * y2) * (x3 + t * y3)) =
      x1 * (x2 * x3) +
      (x1 * (x2 * y3) + x1 * (y2 * x3) + y1 * (x2 * x3)) * t +
      (y1 * (y2 * x3) + y1 * (x2 * y3) + x1 * (y2 * y3)) * (t * t) +
      y1 * (y2 * y3) * (t * t * t) := by
    intro x1 y1 x2 y2 x3 y3
    simp only [Field.left_distrib, Field.right_distrib]
    have c1 : x1 * (x2 * (t * y3)) = x1 * (x2 * y3) * t := by ac_rfl
    have c2 : x1 * (t * y2 * x3) = x1 * (y2 * x3) * t := by ac_rfl
    have c3 : t * y1 * (x2 * x3) = y1 * (x2 * x3) * t := by ac_rfl
    have c4 : x1 * (t * y2 * (t * y3)) = x1 * (y2 * y3) * (t * t) := by ac_rfl
    have c5 : t * y1 * (x2 * (t * y3)) = y1 * (x2 * y3) * (t * t) := by ac_rfl
    have c6 : t * y1 * (t * y2 * x3) = y1 * (y2 * x3) * (t * t) := by ac_rfl
    have c7 : t * y1 * (t * y2 * (t * y3)) = y1 * (y2 * y3) * (t * t * t) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7]; ac_rfl
  change Field.ofNat 3 * (a2 + t * b2) * (a4 + t * b4) * (a4 + t * b4) -
         Field.ofNat 2 * (a5 + t * b5) * ((a2 + t * b2) * (a3 + t * b3) + (a1 + t * b1) * (a4 + t * b4)) =
         (Field.ofNat 3 * a2 * a4 * a4 - Field.ofNat 2 * a5 * (a2 * a3 + a1 * a4)) +
         (0 * b ⟨0, by omega⟩ + -(Field.ofNat 2 * a4 * a5) * b1 +
           (Field.ofNat 3 * a4 * a4 - Field.ofNat 2 * a3 * a5) * b2 +
           -(Field.ofNat 2 * a2 * a5) * b3 +
           (Field.ofNat 6 * a2 * a4 - Field.ofNat 2 * a1 * a5) * b4 +
           -(Field.ofNat 2 * (a2 * a3 + a1 * a4)) * b5) * t +
         (0 * a ⟨0, by omega⟩ + -(Field.ofNat 2 * b4 * b5) * a1 +
           (Field.ofNat 3 * b4 * b4 - Field.ofNat 2 * b3 * b5) * a2 +
           -(Field.ofNat 2 * b2 * b5) * a3 +
           (Field.ofNat 6 * b2 * b4 - Field.ofNat 2 * b1 * b5) * a4 +
           -(Field.ofNat 2 * (b2 * b3 + b1 * b4)) * a5) * (t * t) +
         (Field.ofNat 3 * b2 * b4 * b4 - Field.ofNat 2 * b5 * (b2 * b3 + b1 * b4)) * (t * t * t)
  rw [hP1, Field.mul_assoc (Field.ofNat 2), Field.left_distrib (a5 + t * b5),
      hP2_term a5 b5 a2 b2 a3 b3, hP2_term a5 b5 a1 b1 a4 b4]
  simp only [Field.zero_mul, Field.zero_add, Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib,
             Field.neg_mul, Field.neg_add]
  -- Normalize every monomial product so `ac_rfl` closes immediately!
  have u1 : Field.ofNat 2 * (a5 * (a2 * a3)) = Field.ofNat 2 * a5 * (a2 * a3) := by ac_rfl
  have u2 : Field.ofNat 2 * (a5 * (a1 * a4)) = Field.ofNat 2 * a5 * (a1 * a4) := by ac_rfl
  have u3 : Field.ofNat 2 * (b5 * (b2 * b3) * (t * t * t)) = Field.ofNat 2 * b5 * (b2 * b3) * (t * t * t) := by ac_rfl
  have u4 : Field.ofNat 2 * (b5 * (b1 * b4) * (t * t * t)) = Field.ofNat 2 * b5 * (b1 * b4) * (t * t * t) := by ac_rfl
  have u5 : Field.ofNat 2 * (a5 * (a2 * b3) * t) = Field.ofNat 2 * a2 * a5 * b3 * t := by ac_rfl
  have u6 : Field.ofNat 2 * (a5 * (b2 * a3) * t) = Field.ofNat 2 * a3 * a5 * b2 * t := by ac_rfl
  have u7 : Field.ofNat 2 * (b5 * (a2 * a3) * t) = Field.ofNat 2 * (a2 * a3) * b5 * t := by ac_rfl
  have u8 : Field.ofNat 2 * (a5 * (a1 * b4) * t) = Field.ofNat 2 * a1 * a5 * b4 * t := by ac_rfl
  have u9 : Field.ofNat 2 * (a5 * (b1 * a4) * t) = Field.ofNat 2 * a4 * a5 * b1 * t := by ac_rfl
  have u10 : Field.ofNat 2 * (b5 * (a1 * a4) * t) = Field.ofNat 2 * (a1 * a4) * b5 * t := by ac_rfl
  have u11 : Field.ofNat 2 * (b5 * (b2 * a3) * (t * t)) = Field.ofNat 2 * b2 * b5 * a3 * (t * t) := by ac_rfl
  have u12 : Field.ofNat 2 * (b5 * (a2 * b3) * (t * t)) = Field.ofNat 2 * b3 * b5 * a2 * (t * t) := by ac_rfl
  have u13 : Field.ofNat 2 * (a5 * (b2 * b3) * (t * t)) = Field.ofNat 2 * (b2 * b3) * a5 * (t * t) := by ac_rfl
  have u14 : Field.ofNat 2 * (b5 * (b1 * a4) * (t * t)) = Field.ofNat 2 * b1 * b5 * a4 * (t * t) := by ac_rfl
  have u15 : Field.ofNat 2 * (b5 * (a1 * b4) * (t * t)) = Field.ofNat 2 * b4 * b5 * a1 * (t * t) := by ac_rfl
  have u16 : Field.ofNat 2 * (a5 * (b1 * b4) * (t * t)) = Field.ofNat 2 * (b1 * b4) * a5 * (t * t) := by ac_rfl
  rw [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
  ac_rfl

/-- **Exact Gradient Taylor Expansion (`gradQ123_taylor`):**
`gradQ123 (a + t • b) k = gradQ123 a k + HQ123 a b k * t + gradQ123 b k * t²`. -/
theorem gradQ123_taylor (a b : Fin 6 → F) (t : F) (k : Fin 6) :
    gradQ123 (fun j => a j + t * b j) k =
      gradQ123 a k + HQ123 a b k * t + gradQ123 b k * (t * t) := by
  have hprod : ∀ (x1 y1 x2 y2 : F),
      (x1 + t * y1) * (x2 + t * y2) =
      x1 * x2 + (x1 * y2 + y1 * x2) * t + (y1 * y2) * (t * t) := by
    intro x1 y1 x2 y2
    rw [Field.left_distrib, Field.right_distrib, Field.right_distrib, Field.right_distrib]
    have c1 : x1 * (t * y2) = x1 * y2 * t := by ac_rfl
    have c2 : t * y1 * x2 = y1 * x2 * t := by ac_rfl
    have c3 : t * y1 * (t * y2) = y1 * y2 * (t * t) := by ac_rfl
    rw [c1, c2, c3]; ac_rfl
  rcases k with ⟨kv, _⟩
  match kv with
  | 0 => simp [gradQ123, HQ123, Field.zero_mul, Field.add_zero]
  | 1 =>
    simp only [gradQ123, HQ123]
    rw [Field.mul_assoc (Field.ofNat 2), hprod]
    simp only [Field.left_distrib, Field.right_distrib, Field.neg_add, Field.neg_mul]
    have e0 : Field.ofNat 2 * (a ⟨4, by omega⟩ * a ⟨5, by omega⟩) = Field.ofNat 2 * a ⟨4, by omega⟩ * a ⟨5, by omega⟩ := by ac_rfl
    have e1 : Field.ofNat 2 * (a ⟨4, by omega⟩ * b ⟨5, by omega⟩ * t) = Field.ofNat 2 * (a ⟨4, by omega⟩ * b ⟨5, by omega⟩) * t := by ac_rfl
    have e2 : Field.ofNat 2 * (b ⟨4, by omega⟩ * a ⟨5, by omega⟩ * t) = Field.ofNat 2 * (b ⟨4, by omega⟩ * a ⟨5, by omega⟩) * t := by ac_rfl
    have e3 : Field.ofNat 2 * (b ⟨4, by omega⟩ * b ⟨5, by omega⟩ * (t * t)) = Field.ofNat 2 * b ⟨4, by omega⟩ * b ⟨5, by omega⟩ * (t * t) := by ac_rfl
    rw [e0, e1, e2, e3]
  | 2 =>
    simp only [gradQ123, HQ123]
    rw [Field.mul_assoc (Field.ofNat 3), Field.mul_assoc (Field.ofNat 2), hprod, hprod, ofNat6_eq_add]
    simp only [Field.left_distrib, Field.sub_eq_add_neg, Field.right_distrib, Field.neg_add, Field.neg_mul]
    have e0 : Field.ofNat 3 * (a ⟨4, by omega⟩ * a ⟨4, by omega⟩) = Field.ofNat 3 * a ⟨4, by omega⟩ * a ⟨4, by omega⟩ := by ac_rfl
    have e1 : Field.ofNat 3 * (a ⟨4, by omega⟩ * b ⟨4, by omega⟩ * t) = Field.ofNat 3 * a ⟨4, by omega⟩ * b ⟨4, by omega⟩ * t := by ac_rfl
    have e2 : Field.ofNat 3 * (b ⟨4, by omega⟩ * a ⟨4, by omega⟩ * t) = Field.ofNat 3 * a ⟨4, by omega⟩ * b ⟨4, by omega⟩ * t := by ac_rfl
    have e3 : Field.ofNat 3 * (b ⟨4, by omega⟩ * b ⟨4, by omega⟩ * (t * t)) = Field.ofNat 3 * b ⟨4, by omega⟩ * b ⟨4, by omega⟩ * (t * t) := by ac_rfl
    have e4 : Field.ofNat 2 * (a ⟨3, by omega⟩ * a ⟨5, by omega⟩) = Field.ofNat 2 * a ⟨3, by omega⟩ * a ⟨5, by omega⟩ := by ac_rfl
    have e5 : Field.ofNat 2 * (a ⟨3, by omega⟩ * b ⟨5, by omega⟩ * t) = Field.ofNat 2 * (a ⟨3, by omega⟩ * b ⟨5, by omega⟩) * t := by ac_rfl
    have e6 : Field.ofNat 2 * (b ⟨3, by omega⟩ * a ⟨5, by omega⟩ * t) = Field.ofNat 2 * (b ⟨3, by omega⟩ * a ⟨5, by omega⟩) * t := by ac_rfl
    have e7 : Field.ofNat 2 * (b ⟨3, by omega⟩ * b ⟨5, by omega⟩ * (t * t)) = Field.ofNat 2 * b ⟨3, by omega⟩ * b ⟨5, by omega⟩ * (t * t) := by ac_rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; ac_rfl
  | 3 =>
    simp only [gradQ123, HQ123]
    rw [Field.mul_assoc (Field.ofNat 2), hprod]
    simp only [Field.left_distrib, Field.right_distrib, Field.neg_add, Field.neg_mul]
    have e0 : Field.ofNat 2 * (a ⟨2, by omega⟩ * a ⟨5, by omega⟩) = Field.ofNat 2 * a ⟨2, by omega⟩ * a ⟨5, by omega⟩ := by ac_rfl
    have e1 : Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨5, by omega⟩ * t) = Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨5, by omega⟩) * t := by ac_rfl
    have e2 : Field.ofNat 2 * (b ⟨2, by omega⟩ * a ⟨5, by omega⟩ * t) = Field.ofNat 2 * (b ⟨2, by omega⟩ * a ⟨5, by omega⟩) * t := by ac_rfl
    have e3 : Field.ofNat 2 * (b ⟨2, by omega⟩ * b ⟨5, by omega⟩ * (t * t)) = Field.ofNat 2 * b ⟨2, by omega⟩ * b ⟨5, by omega⟩ * (t * t) := by ac_rfl
    rw [e0, e1, e2, e3]
  | 4 =>
    simp only [gradQ123, HQ123]
    rw [Field.mul_assoc (Field.ofNat 6), Field.mul_assoc (Field.ofNat 2), hprod, hprod]
    simp only [Field.left_distrib, Field.sub_eq_add_neg, Field.right_distrib, Field.neg_add, Field.neg_mul]
    have e0 : Field.ofNat 6 * (a ⟨2, by omega⟩ * a ⟨4, by omega⟩) = Field.ofNat 6 * a ⟨2, by omega⟩ * a ⟨4, by omega⟩ := by ac_rfl
    have e1 : Field.ofNat 6 * (a ⟨2, by omega⟩ * b ⟨4, by omega⟩ * t) = Field.ofNat 6 * (a ⟨2, by omega⟩ * b ⟨4, by omega⟩) * t := by ac_rfl
    have e2 : Field.ofNat 6 * (b ⟨2, by omega⟩ * a ⟨4, by omega⟩ * t) = Field.ofNat 6 * (b ⟨2, by omega⟩ * a ⟨4, by omega⟩) * t := by ac_rfl
    have e3 : Field.ofNat 6 * (b ⟨2, by omega⟩ * b ⟨4, by omega⟩ * (t * t)) = Field.ofNat 6 * b ⟨2, by omega⟩ * b ⟨4, by omega⟩ * (t * t) := by ac_rfl
    have e4 : Field.ofNat 2 * (a ⟨1, by omega⟩ * a ⟨5, by omega⟩) = Field.ofNat 2 * a ⟨1, by omega⟩ * a ⟨5, by omega⟩ := by ac_rfl
    have e5 : Field.ofNat 2 * (a ⟨1, by omega⟩ * b ⟨5, by omega⟩ * t) = Field.ofNat 2 * (a ⟨1, by omega⟩ * b ⟨5, by omega⟩) * t := by ac_rfl
    have e6 : Field.ofNat 2 * (b ⟨1, by omega⟩ * a ⟨5, by omega⟩ * t) = Field.ofNat 2 * (b ⟨1, by omega⟩ * a ⟨5, by omega⟩) * t := by ac_rfl
    have e7 : Field.ofNat 2 * (b ⟨1, by omega⟩ * b ⟨5, by omega⟩ * (t * t)) = Field.ofNat 2 * b ⟨1, by omega⟩ * b ⟨5, by omega⟩ * (t * t) := by ac_rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; ac_rfl
  | 5 =>
    simp only [gradQ123, HQ123]
    rw [hprod, hprod]
    simp only [Field.left_distrib, Field.right_distrib, Field.neg_add, Field.neg_mul]
    have e1 : Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨3, by omega⟩ * t) = Field.ofNat 2 * (a ⟨2, by omega⟩ * b ⟨3, by omega⟩) * t := by ac_rfl
    have e2 : Field.ofNat 2 * (b ⟨2, by omega⟩ * a ⟨3, by omega⟩ * t) = Field.ofNat 2 * (b ⟨2, by omega⟩ * a ⟨3, by omega⟩) * t := by ac_rfl
    have e3 : Field.ofNat 2 * (a ⟨1, by omega⟩ * b ⟨4, by omega⟩ * t) = Field.ofNat 2 * (a ⟨1, by omega⟩ * b ⟨4, by omega⟩) * t := by ac_rfl
    have e4 : Field.ofNat 2 * (b ⟨1, by omega⟩ * a ⟨4, by omega⟩ * t) = Field.ofNat 2 * (b ⟨1, by omega⟩ * a ⟨4, by omega⟩) * t := by ac_rfl
    have e5 : Field.ofNat 2 * (b ⟨2, by omega⟩ * b ⟨3, by omega⟩ * (t * t)) = Field.ofNat 2 * (b ⟨2, by omega⟩ * b ⟨3, by omega⟩) * (t * t) := by ac_rfl
    have e6 : Field.ofNat 2 * (b ⟨1, by omega⟩ * b ⟨4, by omega⟩ * (t * t)) = Field.ofNat 2 * (b ⟨1, by omega⟩ * b ⟨4, by omega⟩) * (t * t) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]; ac_rfl

/-- **Linear Shift Formula along `h* = (h0, h1, 1, 0, 0, 0)` (`Q123v_shift_h2`):**
When `g₂ = 0`, `Q123v (g + s • h*)` is LINEAR in `s` with slope `3 g₄² - 2 g₃ g₅ - 2 h₁ g₄ g₅`! -/
theorem Q123v_shift_h2 (g hstar : Fin 6 → F) (s : F)
    (hg2 : g ⟨2, by omega⟩ = 0)
    (hh2 : hstar ⟨2, by omega⟩ = 1)
    (hh3 : hstar ⟨3, by omega⟩ = 0)
    (hh4 : hstar ⟨4, by omega⟩ = 0)
    (hh5 : hstar ⟨5, by omega⟩ = 0) :
    Q123v (fun k => g k + s * hstar k) =
      -(Field.ofNat 2 * g ⟨1, by omega⟩ * g ⟨4, by omega⟩ * g ⟨5, by omega⟩) +
      (Field.ofNat 3 * g ⟨4, by omega⟩ * g ⟨4, by omega⟩ -
       Field.ofNat 2 * g ⟨3, by omega⟩ * g ⟨5, by omega⟩ -
       Field.ofNat 2 * hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩ * g ⟨5, by omega⟩) * s := by
  unfold Q123v
  dsimp only
  rw [hg2, hh2, hh3, hh4, hh5]
  simp only [Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero,
             Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.neg_mul, Field.neg_add]
  have e1 : Field.ofNat 3 * s * g ⟨4, by omega⟩ * g ⟨4, by omega⟩ =
            Field.ofNat 3 * g ⟨4, by omega⟩ * g ⟨4, by omega⟩ * s := by ac_rfl
  have e2 : Field.ofNat 2 * g ⟨5, by omega⟩ * (s * g ⟨3, by omega⟩) =
            Field.ofNat 2 * g ⟨3, by omega⟩ * g ⟨5, by omega⟩ * s := by ac_rfl
  have e3 : Field.ofNat 2 * g ⟨5, by omega⟩ * (g ⟨1, by omega⟩ * g ⟨4, by omega⟩) =
            Field.ofNat 2 * g ⟨1, by omega⟩ * g ⟨4, by omega⟩ * g ⟨5, by omega⟩ := by ac_rfl
  have e4 : Field.ofNat 2 * g ⟨5, by omega⟩ * (s * hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩) =
            Field.ofNat 2 * hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩ * g ⟨5, by omega⟩ * s := by ac_rfl
  rw [e1, e2, e3, e4]; ac_rfl

/-- **Linear Shift Formula along `h* = (h0, h1, 0, h3, 0, 0)` (`Q123v_shift_h13`):**
`Q123v (g + s • h*) = Q123v g + (-(2 g₅ (h₃ g₂ + h₁ g₄))) * s`! -/
theorem Q123v_shift_h13 (g hstar : Fin 6 → F) (s : F)
    (hh2 : hstar ⟨2, by omega⟩ = 0)
    (hh4 : hstar ⟨4, by omega⟩ = 0)
    (hh5 : hstar ⟨5, by omega⟩ = 0) :
    Q123v (fun k => g k + s * hstar k) =
      Q123v g + (-(Field.ofNat 2 * g ⟨5, by omega⟩ *
        (hstar ⟨3, by omega⟩ * g ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩))) * s := by
  unfold Q123v
  dsimp only
  rw [hh2, hh4, hh5]
  simp only [Field.mul_zero, Field.add_zero, Field.sub_eq_add_neg,
             Field.left_distrib, Field.right_distrib, Field.neg_mul, Field.neg_add]
  have e1 : Field.ofNat 2 * g ⟨5, by omega⟩ * (g ⟨2, by omega⟩ * (s * hstar ⟨3, by omega⟩)) =
            Field.ofNat 2 * g ⟨5, by omega⟩ * (hstar ⟨3, by omega⟩ * g ⟨2, by omega⟩) * s := by ac_rfl
  have e2 : Field.ofNat 2 * g ⟨5, by omega⟩ * (s * hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩) =
            Field.ofNat 2 * g ⟨5, by omega⟩ * (hstar ⟨1, by omega⟩ * g ⟨4, by omega⟩) * s := by ac_rfl
  rw [e1, e2]; ac_rfl

end CubicCalculus

end MonomialRank
