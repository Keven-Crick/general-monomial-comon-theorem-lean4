import MonomialRank.Order6Branch1

/-!
# Branch 2 of the Exact Tensor Rank Proof for `D_{1, 2, 3}` (`char ∉ {2, 3}`)

Pure-`Init` Lean `4.37.0` proof of **`d123_branch2_contra`**:
if a rank-11 point configuration `p : Fin 11 → Fin 6 → F` satisfying `Caps123 F p` admits any
non-annihilator hyperplane holding `≥ 7` points, then `False`.

Proof structure:
1. Choose a non-annihilator hyperplane `hstar` of maximal incidence `M ∈ {7, 8}`, normalize
   `hstar skip = 1` (`skip ∈ {1, 2, 3}`, `hstar 4 = hstar 5 = 0`), and prove `S = ker hstar ∩ P`
   spans `H*` (`branch2_S_spans_F5`).
2. Extending any 5-point basis `idxS` of `S` by any `t ∈ T = P \ S` yields a 6-point basis of `F^6`
   whose dual basis `(f_t i1, f_t i2)` satisfies `Q123v = 0` identically on `span(f_t i1, f_t i2)`
   via `d123_pencil_Q_zero` (`branch2_span_Q_zero`).
3. **Case 2A (`hstar 2 = 1`, `hstar 3 = 0`):** `Q123v_shift_h2` has `λ³`-coefficient `3 * sv0(t) = 0`,
   forcing `dotF v0 (p t) = 0` for all `t ∈ T`, hence `|ker v0| ≥ 3 + |T| ≥ 6 > 5` (`C.cap6`).
4. **Case 2B (`hstar 2 = 0`, `|S| = 7`, `|T| = 4`):** subtracting `Q123v_shift_h13` at two points
   `t1, t2 ∈ T` with `sv0 t1 ≠ sv0 t2` forces `hstar 3 * v0 2 + hstar 1 = 0` and `hstar 3 * v1 2 = 0`.
   - **Subcase 2B-i (`hstar 3 = 0, hstar 1 = 1`):** `1 = 0` immediately.
   - **Subcase 2B-ii (`hstar 3 = 1`):** every `(4,5) ≠ (0,0)` dual vector satisfies `u 2 + h1 * u 4 = 0`;
     a dual vector `u_{k0}` violating this has `u_{k0} 4 = u_{k0} 5 = 0`, `u_{k0} 2 ≠ 0`, and
     `dual_basis_swap` in `F^5` forces `u_{k0}` to kill all `2` points of `S \ B_S` (so `≥ 6` of `S`),
     then `C.cap5` forces `u_{k0}` to kill all `4` points of `T`, giving `10 ≤ |ker u_{k0}| ≤ 8`!
-/

namespace MonomialRank

section Order6Branch2

variable {F : Type} [Field F]

/-- Scaling invariance of `Q123v`: `Q123v (s • c) = s³ * Q123v c`. -/
private theorem Q123v_scale (s : F) (c : Fin 6 → F) :
    Q123v (fun a => s * c a) = (s * s * s) * Q123v c := by
  unfold Q123v
  rw [Field.mul_sub]
  have e1 : Field.ofNat 3 * (s * c ⟨2, by omega⟩) * (s * c ⟨4, by omega⟩) * (s * c ⟨4, by omega⟩) =
            s * s * s * (Field.ofNat 3 * c ⟨2, by omega⟩ * c ⟨4, by omega⟩ * c ⟨4, by omega⟩) := by ac_rfl
  have e2 : Field.ofNat 2 * (s * c ⟨5, by omega⟩) *
              (s * c ⟨2, by omega⟩ * (s * c ⟨3, by omega⟩) + s * c ⟨1, by omega⟩ * (s * c ⟨4, by omega⟩)) =
            s * s * s * (Field.ofNat 2 * c ⟨5, by omega⟩ *
              (c ⟨2, by omega⟩ * c ⟨3, by omega⟩ + c ⟨1, by omega⟩ * c ⟨4, by omega⟩)) := by
    simp only [Field.left_distrib]
    have a1 : Field.ofNat 2 * (s * c ⟨5, by omega⟩) * (s * c ⟨2, by omega⟩ * (s * c ⟨3, by omega⟩)) =
              s * s * s * (Field.ofNat 2 * c ⟨5, by omega⟩ * (c ⟨2, by omega⟩ * c ⟨3, by omega⟩)) := by ac_rfl
    have a2 : Field.ofNat 2 * (s * c ⟨5, by omega⟩) * (s * c ⟨1, by omega⟩ * (s * c ⟨4, by omega⟩)) =
              s * s * s * (Field.ofNat 2 * c ⟨5, by omega⟩ * (c ⟨1, by omega⟩ * c ⟨4, by omega⟩)) := by ac_rfl
    rw [a1, a2]
  rw [e1, e2]

/-- If `Q123v` and its directional derivatives vanish on `(x, y)`, then `Q123v (A • x + B • y) = 0` for all `A, B`. -/
private theorem Q123v_lincomb_zero {x y : Fin 6 → F}
    (hQx : Q123v x = 0) (hgxy : dot6 (gradQ123 x) y = 0)
    (hgyx : dot6 (gradQ123 y) x = 0) (hQy : Q123v y = 0)
    (A B : F) :
    Q123v (fun a => A * x a + B * y a) = 0 := by
  by_cases hA : A = 0
  · subst hA
    have heq : (fun a => 0 * x a + B * y a) = (fun a => B * y a) := by
      funext a; rw [Field.zero_mul, Field.zero_add]
    rw [heq, Q123v_scale, hQy, Field.mul_zero]
  · let t : F := B * Field.inv A
    have heq : (fun a => A * x a + B * y a) = (fun a => A * (x a + t * y a)) := by
      funext a; dsimp only [t]
      rw [Field.left_distrib, show A * (B * Field.inv A * y a) = (A * Field.inv A) * (B * y a) by ac_rfl,
          Field.mul_inv_cancel A hA, Field.one_mul]
    rw [heq, Q123v_scale, Q123v_taylor, hQx, hgxy, hgyx, hQy]
    simp [Field.zero_mul, Field.add_zero, Field.mul_zero]

/-- In any field of `char ∉ {2, 3}`, `0, 1, 2, 3` are pairwise distinct (`Fin 4 → F` injective). -/
private def fourElems (F : Type) [Field F] : Fin 4 → F := fun i => Field.ofNat i.val

private theorem fourElems_inj (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0) :
    ∀ a b : Fin 4, fourElems F a = fourElems F b → a = b := by
  have h01 : (0 : F) ≠ 1 := fun h => Field.one_ne_zero h.symm
  have h12 : (1 : F) ≠ Field.ofNat 2 := fun h => by
    have h2e : Field.ofNat (F := F) 2 = 1 + 1 := by simp [Field.ofNat, Field.zero_add]
    rw [h2e] at h
    have hs := congrArg (fun z => z - 1) h
    rw [Field.sub_self, Field.add_sub_cancel] at hs
    exact Field.one_ne_zero hs.symm
  have h13 : (1 : F) ≠ Field.ofNat 3 := fun h => by
    have h3e : Field.ofNat (F := F) 3 = Field.ofNat 2 + 1 := by simp [Field.ofNat]
    rw [h3e] at h
    have hs := congrArg (fun z => z - 1) h
    rw [Field.sub_self, Field.add_sub_cancel] at hs
    exact h2 hs.symm
  have h23 : Field.ofNat (F := F) 2 ≠ Field.ofNat 3 := fun h => by
    have h3e : Field.ofNat (F := F) 3 = Field.ofNat 2 + 1 := by simp [Field.ofNat]
    rw [h3e] at h
    have hs := congrArg (fun z => z - Field.ofNat 2) h
    rw [Field.sub_self, Field.add_comm (Field.ofNat 2) 1, Field.add_sub_cancel] at hs
    exact Field.one_ne_zero hs.symm
  intro a b heq
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  unfold fourElems at heq; dsimp only at heq
  have hof0 : Field.ofNat (F := F) 0 = 0 := rfl
  have hof1 : Field.ofNat (F := F) 1 = 1 := by simp [Field.ofNat, Field.zero_add]
  match av, bv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 => rw [hof0, hof1] at heq; exact absurd heq h01
  | 1, 0 => rw [hof0, hof1] at heq; exact absurd heq.symm h01
  | 0, 2 => rw [hof0] at heq; exact absurd heq.symm h2
  | 2, 0 => rw [hof0] at heq; exact absurd heq h2
  | 0, 3 => rw [hof0] at heq; exact absurd heq.symm h3
  | 3, 0 => rw [hof0] at heq; exact absurd heq h3
  | 1, 2 => rw [hof1] at heq; exact absurd heq h12
  | 2, 1 => rw [hof1] at heq; exact absurd heq.symm h12
  | 1, 3 => rw [hof1] at heq; exact absurd heq h13
  | 3, 1 => rw [hof1] at heq; exact absurd heq.symm h13
  | 2, 3 => exact absurd heq h23
  | 3, 2 => exact absurd heq.symm h23

/-- Bounded maximum of a `Nat`-valued function on a nonempty subtype bounded above by `K`. -/
private theorem exists_max_bounded {α : Type} (P : α → Prop) (f : α → Nat) (K : Nat) :
    (∀ x, P x → f x ≤ K) → (∃ x, P x) →
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction K with
  | zero =>
    intro hb hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy => by have := hb y hy; omega⟩
  | succ k ih =>
    intro hb hne
    by_cases htop : ∃ x, P x ∧ f x = k + 1
    · obtain ⟨x, hx, hfx⟩ := htop
      exact ⟨x, hx, fun y hy => by have := hb y hy; omega⟩
    · exact ih (fun y hy => by
        have := hb y hy
        by_cases he : f y = k + 1
        · exact absurd ⟨y, hy, he⟩ htop
        · omega) hne

/-- Existence of a `0` entry in `Fin 5` via `removeIdx skip`: coordinates `3, 4` map to `4, 5` when `skip < 4`. -/
private theorem removeIdx_3_eq_4 (skip : Fin 6) (hskip : skip.val < 4) :
    removeIdx skip ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
  apply Fin.ext; rw [removeIdx_val]
  change (if 3 < skip.val then 3 else 4) = 4
  have hn : ¬ (3 < skip.val) := by omega
  simp [hn]

private theorem removeIdx_4_eq_5 (skip : Fin 6) (hskip : skip.val < 4) :
    removeIdx skip ⟨4, by omega⟩ = ⟨5, by omega⟩ := by
  apply Fin.ext; rw [removeIdx_val]
  change (if 4 < skip.val then 4 else 5) = 5
  have hn : ¬ (4 < skip.val) := by omega
  simp [hn]

/-- Normalized `(4, 5)`-basis vectors in `span(u1, u2)`: `(normV0 4, normV0 5) = (1, 0)`, `(normV1 4, normV1 5) = (0, 1)`. -/
private def normV0 (u1 u2 : Fin 6 → F) : Fin 6 → F :=
  fun a => Field.inv (det45 u1 u2) * (u2 ⟨5, by omega⟩ * u1 a - u1 ⟨5, by omega⟩ * u2 a)

private def normV1 (u1 u2 : Fin 6 → F) : Fin 6 → F :=
  fun a => Field.inv (det45 u1 u2) * (u1 ⟨4, by omega⟩ * u2 a - u2 ⟨4, by omega⟩ * u1 a)

private def shiftCoef (hstar v pt : Fin 6 → F) : F :=
  -(dotF v pt * Field.inv (dotF hstar pt))

/-- From a 5-point basis `(idxS, g)` of `H*` (`skip < 4`), extract `i1, i2 : Fin 5` with `det45 ≠ 0`. -/
private theorem branch2_exists_det45 {p : Fin 11 → Fin 6 → F} (skip : Fin 6) (hskip : skip.val < 4)
    {idxS : Fin 5 → Fin 11} {g : Fin 5 → Fin 5 → F}
    (hg_right : ∀ a b : Fin 5, finSum 5 (fun i => proj5 skip (p (idxS i)) a * g i b) = if a = b then 1 else 0) :
    ∃ i1 i2 : Fin 5, det45 (lift5 skip (g i1)) (lift5 skip (g i2)) ≠ 0 := by
  have h4 : ∀ i : Fin 5, lift5 skip (g i) ⟨4, by omega⟩ = g i ⟨3, by omega⟩ := fun i => by
    rw [← removeIdx_3_eq_4 skip hskip, lift5_removeIdx]
  have h5 : ∀ i : Fin 5, lift5 skip (g i) ⟨5, by omega⟩ = g i ⟨4, by omega⟩ := fun i => by
    rw [← removeIdx_4_eq_5 skip hskip, lift5_removeIdx]
  have hex1 : ∃ i1 : Fin 5, g i1 ⟨3, by omega⟩ ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i : Fin 5, g i ⟨3, by omega⟩ = 0 := fun i => Classical.byContradiction (fun h => hnone ⟨i, h⟩)
    have hd := hg_right ⟨3, by omega⟩ ⟨3, by omega⟩; simp only [↓reduceIte] at hd
    rw [finSum_congr (fun i => by rw [hall i, Field.mul_zero]), finSum_const_zero] at hd
    exact Field.one_ne_zero hd.symm
  obtain ⟨i1, hi1⟩ := hex1
  have hex2 : ∃ i2 : Fin 5, g i1 ⟨3, by omega⟩ * g i2 ⟨4, by omega⟩ - g i1 ⟨4, by omega⟩ * g i2 ⟨3, by omega⟩ ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ j : Fin 5, g i1 ⟨3, by omega⟩ * g j ⟨4, by omega⟩ - g i1 ⟨4, by omega⟩ * g j ⟨3, by omega⟩ = 0 :=
      fun j => Classical.byContradiction (fun h => hnone ⟨j, h⟩)
    have hsum : finSum 5 (fun j => proj5 skip (p (idxS j)) ⟨4, by omega⟩ *
        (g i1 ⟨3, by omega⟩ * g j ⟨4, by omega⟩ - g i1 ⟨4, by omega⟩ * g j ⟨3, by omega⟩)) = 0 := by
      rw [finSum_congr (fun j => by rw [hall j, Field.mul_zero]), finSum_const_zero]
    have hcalc : finSum 5 (fun j => proj5 skip (p (idxS j)) ⟨4, by omega⟩ *
        (g i1 ⟨3, by omega⟩ * g j ⟨4, by omega⟩ - g i1 ⟨4, by omega⟩ * g j ⟨3, by omega⟩)) =
        g i1 ⟨3, by omega⟩ := by
      have h1 : ∀ j : Fin 5, proj5 skip (p (idxS j)) ⟨4, by omega⟩ *
          (g i1 ⟨3, by omega⟩ * g j ⟨4, by omega⟩ - g i1 ⟨4, by omega⟩ * g j ⟨3, by omega⟩) =
          g i1 ⟨3, by omega⟩ * (proj5 skip (p (idxS j)) ⟨4, by omega⟩ * g j ⟨4, by omega⟩) -
          g i1 ⟨4, by omega⟩ * (proj5 skip (p (idxS j)) ⟨4, by omega⟩ * g j ⟨3, by omega⟩) := fun j => by
        rw [Field.mul_sub,
            show proj5 skip (p (idxS j)) ⟨4, by omega⟩ * (g i1 ⟨3, by omega⟩ * g j ⟨4, by omega⟩) =
                 g i1 ⟨3, by omega⟩ * (proj5 skip (p (idxS j)) ⟨4, by omega⟩ * g j ⟨4, by omega⟩) by ac_rfl,
            show proj5 skip (p (idxS j)) ⟨4, by omega⟩ * (g i1 ⟨4, by omega⟩ * g j ⟨3, by omega⟩) =
                 g i1 ⟨4, by omega⟩ * (proj5 skip (p (idxS j)) ⟨4, by omega⟩ * g j ⟨3, by omega⟩) by ac_rfl]
      rw [finSum_congr h1, finSum_sub, finSum_mul_left, finSum_mul_left,
          hg_right ⟨4, by omega⟩ ⟨4, by omega⟩, hg_right ⟨4, by omega⟩ ⟨3, by omega⟩]
      simp only [↓reduceIte, show (⟨4, by omega⟩ : Fin 5) ≠ ⟨3, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Field.mul_one, Field.mul_zero, Field.sub_zero]
    rw [hcalc] at hsum; exact hi1 hsum
  obtain ⟨i2, hi2⟩ := hex2
  exact ⟨i1, i2, by unfold det45; rw [h4, h5, h4, h5]; exact hi2⟩

/-- **Core Branch-2 Span Vanishing Lemma (`branch2_span_Q_zero`):**
Given a 5-point basis `(idxS, g)` of `S = ker hstar ∩ P`, `i1, i2 : Fin 5` with `det45 u1 u2 ≠ 0`,
define the normalized basis `v0, v1 ∈ span(u1, u2)` with `(v0 4, v0 5) = (1, 0)` and `(v1 4, v1 5) = (0, 1)`.
Then for EVERY `t ∈ T` (`dotF hstar (p t) ≠ 0`) and EVERY `lam : F`:
`Q123v ((lam • v0 + v1) + (lam * sv0 t + sv1 t) • hstar) = 0`! -/
private theorem branch2_span_Q_zero {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    (hstar : Fin 6 → F) (skip : Fin 6)
    (hh4 : hstar ⟨4, by omega⟩ = 0) (hh5 : hstar ⟨5, by omega⟩ = 0)
    {idxS : Fin 5 → Fin 11} {g : Fin 5 → Fin 5 → F}
    (hidxS_S : ∀ m : Fin 5, dotF hstar (p (idxS m)) = 0)
    (hg_left : ∀ i j : Fin 5, dotF (g i) (proj5 skip (p (idxS j))) = if i = j then 1 else 0)
    (i1 i2 : Fin 5)
    (hdet : det45 (lift5 skip (g i1)) (lift5 skip (g i2)) ≠ 0) :
    (normV0 (lift5 skip (g i1)) (lift5 skip (g i2)) skip = 0 ∧
     normV1 (lift5 skip (g i1)) (lift5 skip (g i2)) skip = 0) ∧
    (normV0 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨4, by omega⟩ = 1 ∧
     normV0 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨5, by omega⟩ = 0 ∧
     normV1 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨4, by omega⟩ = 0 ∧
     normV1 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨5, by omega⟩ = 1) ∧
    (∀ j : Fin 5, j ≠ i1 → j ≠ i2 →
      dotF (normV0 (lift5 skip (g i1)) (lift5 skip (g i2))) (p (idxS j)) = 0 ∧
      dotF (normV1 (lift5 skip (g i1)) (lift5 skip (g i2))) (p (idxS j)) = 0) ∧
    (∀ t : Fin 11, dotF hstar (p t) ≠ 0 → ∀ lam : F,
      Q123v (fun a =>
        (lam * normV0 (lift5 skip (g i1)) (lift5 skip (g i2)) a +
               normV1 (lift5 skip (g i1)) (lift5 skip (g i2)) a) +
        (lam * shiftCoef hstar (normV0 (lift5 skip (g i1)) (lift5 skip (g i2))) (p t) +
               shiftCoef hstar (normV1 (lift5 skip (g i1)) (lift5 skip (g i2))) (p t)) * hstar a) = 0) := by
  let u1 := lift5 skip (g i1)
  let u2 := lift5 skip (g i2)
  let d := det45 u1 u2
  let v0 := normV0 u1 u2
  let v1 := normV1 u1 u2
  have hv_skip : v0 skip = 0 ∧ v1 skip = 0 := by
    constructor <;> (dsimp only [v0, v1, normV0, normV1, u1, u2]; rw [lift5_skip, lift5_skip]; simp [Field.mul_zero, Field.sub_self])
  have hv_45 : v0 ⟨4, by omega⟩ = 1 ∧ v0 ⟨5, by omega⟩ = 0 ∧ v1 ⟨4, by omega⟩ = 0 ∧ v1 ⟨5, by omega⟩ = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [v0, normV0, det45]
      rw [show u2 ⟨5, by omega⟩ * u1 ⟨4, by omega⟩ = u1 ⟨4, by omega⟩ * u2 ⟨5, by omega⟩ by ac_rfl]
      exact Field.inv_mul_cancel hdet
    · dsimp only [v0, normV0]
      rw [show u2 ⟨5, by omega⟩ * u1 ⟨5, by omega⟩ = u1 ⟨5, by omega⟩ * u2 ⟨5, by omega⟩ by ac_rfl,
          Field.sub_self, Field.mul_zero]
    · dsimp only [v1, normV1]
      rw [show u1 ⟨4, by omega⟩ * u2 ⟨4, by omega⟩ = u2 ⟨4, by omega⟩ * u1 ⟨4, by omega⟩ by ac_rfl,
          Field.sub_self, Field.mul_zero]
    · dsimp only [v1, normV1, det45]
      rw [show u2 ⟨4, by omega⟩ * u1 ⟨5, by omega⟩ = u1 ⟨5, by omega⟩ * u2 ⟨4, by omega⟩ by ac_rfl]
      exact Field.inv_mul_cancel hdet
  have hv_B : ∀ j : Fin 5, j ≠ i1 → j ≠ i2 → dotF v0 (p (idxS j)) = 0 ∧ dotF v1 (p (idxS j)) = 0 := by
    intro j hj1 hj2
    have hu1j : dotF u1 (p (idxS j)) = 0 := by
      dsimp only [u1]; rw [dotF_lift5, hg_left i1 j]; simp [Ne.symm hj1]
    have hu2j : dotF u2 (p (idxS j)) = 0 := by
      dsimp only [u2]; rw [dotF_lift5, hg_left i2 j]; simp [Ne.symm hj2]
    constructor
    · change dotF (fun a => Field.inv (det45 u1 u2) * (u2 ⟨5, by omega⟩ * u1 a - u1 ⟨5, by omega⟩ * u2 a)) (p (idxS j)) = 0
      rw [dotF_scale_left, dotF_sub_left, dotF_scale_left, dotF_scale_left, hu1j, hu2j]
      simp [Field.mul_zero, Field.sub_self]
    · change dotF (fun a => Field.inv (det45 u1 u2) * (u1 ⟨4, by omega⟩ * u2 a - u2 ⟨4, by omega⟩ * u1 a)) (p (idxS j)) = 0
      rw [dotF_scale_left, dotF_sub_left, dotF_scale_left, dotF_scale_left, hu1j, hu2j]
      simp [Field.mul_zero, Field.sub_self]
  refine ⟨hv_skip, hv_45, hv_B, ?_⟩
  intro t ht lam
  let sv0 := shiftCoef hstar v0 (p t)
  let sv1 := shiftCoef hstar v1 (p t)
  -- Build 6-point basis `(idxS 0..4, t)` of `F^6`!
  let ht_inv := Field.inv (dotF hstar (p t))
  let idx6 : Fin 6 → Fin 11 := fun m => if hm : m.val < 5 then idxS ⟨m.val, hm⟩ else t
  let f6 : Fin 6 → Fin 6 → F := fun m a =>
    if hm : m.val < 5 then
      lift5 skip (g ⟨m.val, hm⟩) a - (dotF (lift5 skip (g ⟨m.val, hm⟩)) (p t) * ht_inv) * hstar a
    else ht_inv * hstar a
  have hf6_left : ∀ i j : Fin 6, dotF (f6 i) (p (idx6 j)) = if i = j then 1 else 0 := by
    intro i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · have hfi : f6 i = fun a => lift5 skip (g ⟨i.val, hi⟩) a -
          (dotF (lift5 skip (g ⟨i.val, hi⟩)) (p t) * ht_inv) * hstar a := by
        funext a; dsimp only [f6]; simp only [hi, ↓reduceDIte]
      have hid : idx6 j = idxS ⟨j.val, hj⟩ := by dsimp only [idx6]; simp only [hj, ↓reduceDIte]
      rw [hfi, hid, dotF_sub_left, dotF_scale_left, hidxS_S _, Field.mul_zero, Field.sub_zero,
          dotF_lift5, hg_left ⟨i.val, hi⟩ ⟨j.val, hj⟩]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin 5) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hij, hne]
    · have hfi : f6 i = fun a => lift5 skip (g ⟨i.val, hi⟩) a -
          (dotF (lift5 skip (g ⟨i.val, hi⟩)) (p t) * ht_inv) * hstar a := by
        funext a; dsimp only [f6]; simp only [hi, ↓reduceDIte]
      have hid : idx6 j = t := by dsimp only [idx6]; simp only [hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [hfi, hid, dotF_sub_left, dotF_scale_left]; simp only [hne, ↓reduceIte]
      dsimp only [ht_inv]
      rw [Field.mul_assoc, Field.inv_mul_cancel ht, Field.mul_one, Field.sub_self]
    · have hfi : f6 i = fun a => ht_inv * hstar a := by funext a; dsimp only [f6]; simp only [hi, ↓reduceDIte]
      have hid : idx6 j = idxS ⟨j.val, hj⟩ := by dsimp only [idx6]; simp only [hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
      rw [hfi, hid, dotF_scale_left, hidxS_S _, Field.mul_zero]; simp [hne]
    · have hfi : f6 i = fun a => ht_inv * hstar a := by funext a; dsimp only [f6]; simp only [hi, ↓reduceDIte]
      have hid : idx6 j = t := by dsimp only [idx6]; simp only [hj, ↓reduceDIte]
      have heq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [hfi, hid, dotF_scale_left]; simp only [heq, ↓reduceIte]; exact Field.inv_mul_cancel ht
  let j1 : Fin 6 := ⟨i1.val, by have := i1.isLt; omega⟩
  let j2 : Fin 6 := ⟨i2.val, by have := i2.isLt; omega⟩
  have hfj1 : ∀ a, f6 j1 a = u1 a - (dotF u1 (p t) * ht_inv) * hstar a := fun a => by
    dsimp only [f6, j1, u1]; simp [i1.isLt]
  have hfj2 : ∀ a, f6 j2 a = u2 a - (dotF u2 (p t) * ht_inv) * hstar a := fun a => by
    dsimp only [f6, j2, u2]; simp [i2.isLt]
  have hdet6 : det45 (f6 j1) (f6 j2) ≠ 0 := by
    have heq : det45 (f6 j1) (f6 j2) = det45 u1 u2 := by
      unfold det45; rw [hfj1, hfj1, hfj2, hfj2, hh4, hh5]
      simp [Field.mul_zero, Field.sub_zero]
    rw [heq]; exact hdet
  obtain ⟨hQ1, hg12, hg21, hQ2⟩ := d123_pencil_Q_zero C hf6_left j1 j2 hdet6
  let A : F := Field.inv d * (lam * u2 ⟨5, by omega⟩ - u2 ⟨4, by omega⟩)
  let B : F := Field.inv d * (u1 ⟨4, by omega⟩ - lam * u1 ⟨5, by omega⟩)
  have hcomb : (fun a => (lam * v0 a + v1 a) + (lam * sv0 + sv1) * hstar a) =
               (fun a => A * f6 j1 a + B * f6 j2 a) := by
    funext a
    rw [hfj1 a, hfj2 a]
    -- Show linear part in `(u1 a, u2 a)` matches AND `hstar a` coefficient matches!
    have hlin : lam * v0 a + v1 a = A * u1 a + B * u2 a := by
      dsimp only [v0, v1, normV0, normV1, A, B, d]
      simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.mul_neg, Field.neg_mul]
      have e1 : lam * (Field.inv (det45 u1 u2) * (u2 ⟨5, by omega⟩ * u1 a)) = Field.inv (det45 u1 u2) * (lam * u2 ⟨5, by omega⟩) * u1 a := by ac_rfl
      have e2 : lam * (Field.inv (det45 u1 u2) * (u1 ⟨5, by omega⟩ * u2 a)) = Field.inv (det45 u1 u2) * (lam * u1 ⟨5, by omega⟩) * u2 a := by ac_rfl
      have e3 : Field.inv (det45 u1 u2) * (u1 ⟨4, by omega⟩ * u2 a) = Field.inv (det45 u1 u2) * u1 ⟨4, by omega⟩ * u2 a := by ac_rfl
      have e4 : Field.inv (det45 u1 u2) * (u2 ⟨4, by omega⟩ * u1 a) = Field.inv (det45 u1 u2) * u2 ⟨4, by omega⟩ * u1 a := by ac_rfl
      rw [e1, e2, e3, e4]; ac_rfl
    have hsh : lam * sv0 + sv1 = -(A * (dotF u1 (p t) * ht_inv) + B * (dotF u2 (p t) * ht_inv)) := by
      dsimp only [sv0, sv1, shiftCoef, ht_inv]
      have hdot : lam * dotF v0 (p t) + dotF v1 (p t) = A * dotF u1 (p t) + B * dotF u2 (p t) := by
        have h1 : dotF (fun k => lam * v0 k + v1 k) (p t) = lam * dotF v0 (p t) + dotF v1 (p t) := by
          rw [dotF_add_left, dotF_scale_left]
        have h2 : dotF (fun k => A * u1 k + B * u2 k) (p t) = A * dotF u1 (p t) + B * dotF u2 (p t) := by
          rw [dotF_add_left, dotF_scale_left, dotF_scale_left]
        rw [← h1, ← h2]
        congr 1; funext k
        dsimp only [v0, v1, normV0, normV1, A, B, d]
        simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.mul_neg, Field.neg_mul]
        have e1 : lam * (Field.inv (det45 u1 u2) * (u2 ⟨5, by omega⟩ * u1 k)) = Field.inv (det45 u1 u2) * (lam * u2 ⟨5, by omega⟩) * u1 k := by ac_rfl
        have e2 : lam * (Field.inv (det45 u1 u2) * (u1 ⟨5, by omega⟩ * u2 k)) = Field.inv (det45 u1 u2) * (lam * u1 ⟨5, by omega⟩) * u2 k := by ac_rfl
        have e3 : Field.inv (det45 u1 u2) * (u1 ⟨4, by omega⟩ * u2 k) = Field.inv (det45 u1 u2) * u1 ⟨4, by omega⟩ * u2 k := by ac_rfl
        have e4 : Field.inv (det45 u1 u2) * (u2 ⟨4, by omega⟩ * u1 k) = Field.inv (det45 u1 u2) * u2 ⟨4, by omega⟩ * u1 k := by ac_rfl
        rw [e1, e2, e3, e4]; ac_rfl
      have hmul := congrArg (fun z => -(z * Field.inv (dotF hstar (p t)))) hdot
      simp only [Field.right_distrib, Field.neg_add] at hmul
      rw [show -(lam * dotF v0 (p t) * Field.inv (dotF hstar (p t))) =
               lam * -(dotF v0 (p t) * Field.inv (dotF hstar (p t))) by
            rw [Field.mul_neg, Field.mul_assoc],
          show A * dotF u1 (p t) * Field.inv (dotF hstar (p t)) =
               A * (dotF u1 (p t) * Field.inv (dotF hstar (p t))) by ac_rfl,
          show B * dotF u2 (p t) * Field.inv (dotF hstar (p t)) =
               B * (dotF u2 (p t) * Field.inv (dotF hstar (p t))) by ac_rfl] at hmul
      rw [hmul, Field.neg_add]
    rw [hlin, hsh]
    simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.mul_neg, Field.neg_mul, Field.neg_add]
    have e1 : A * (dotF u1 (p t) * ht_inv * hstar a) = A * (dotF u1 (p t) * ht_inv) * hstar a := by ac_rfl
    have e2 : B * (dotF u2 (p t) * ht_inv * hstar a) = B * (dotF u2 (p t) * ht_inv) * hstar a := by ac_rfl
    rw [e1, e2]; ac_rfl
  rw [hcomb]
  exact Q123v_lincomb_zero hQ1 hg12 hg21 hQ2 A B

/-- Helper: `cardFin` of `{idxS j | j ≠ i1 ∧ j ≠ i2}` is `3` when `i1 ≠ i2` and `idxS` is injective. -/
private theorem cardFin_three_basis5 {idxS : Fin 5 → Fin 11}
    (hinj : ∀ a b, idxS a = idxS b → a = b) (i1 i2 : Fin 5) (h12 : i1 ≠ i2) :
    3 ≤ cardFin 11 (fun r => ∃ j : Fin 5, j ≠ i1 ∧ j ≠ i2 ∧ idxS j = r) := by
  let j2 : Fin 4 :=
    if h : i2.val < i1.val then ⟨i2.val, by have := i1.isLt; omega⟩
    else ⟨i2.val - 1, by have := i2.isLt; have hne : i2.val ≠ i1.val := fun he => h12 (Fin.ext he.symm); omega⟩
  have hj2 : removeIdx i1 j2 = i2 := by
    apply Fin.ext; rw [removeIdx_val]; dsimp only [j2]
    by_cases h : i2.val < i1.val
    · simp [h]
    · have hne : i2.val ≠ i1.val := fun he => h12 (Fin.ext he.symm)
      have hn : ¬ (i2.val - 1 < i1.val) := by omega
      simp [h, hn]; omega
  let e : Fin 3 → Fin 11 := fun a => idxS (removeIdx i1 (removeIdx j2 a))
  apply le_cardFin_of_inj _ e
  · intro a
    refine ⟨removeIdx i1 (removeIdx j2 a), removeIdx_ne i1 _, fun h => ?_, rfl⟩
    rw [← hj2] at h; exact removeIdx_ne j2 a (removeIdx_inj i1 h)
  · intro a b hab
    exact removeIdx_inj j2 (removeIdx_inj i1 (hinj _ _ hab))

/-- Helper: `cardFin` of `{idxS j | j ≠ k}` is `4` when `idxS` is injective. -/
private theorem cardFin_four_basis5 {idxS : Fin 5 → Fin 11}
    (hinj : ∀ a b, idxS a = idxS b → a = b) (k : Fin 5) :
    4 ≤ cardFin 11 (fun r => ∃ j : Fin 5, j ≠ k ∧ idxS j = r) := by
  apply le_cardFin_of_inj _ (fun a : Fin 4 => idxS (removeIdx k a))
  · intro a; exact ⟨removeIdx k a, removeIdx_ne k a, rfl⟩
  · intro a b hab; exact removeIdx_inj k (hinj _ _ hab)

/-- **Case 2B Universal Relation (`branch2B_v0_v1_rel`):**
When `hstar 2 = 0, hstar 4 = 0, hstar 5 = 0`, `|S| = 7`, for ANY 5-point basis `(idxS, g)` of `S`
and `i1, i2` with `det45 u1 u2 ≠ 0`, we have `hstar 3 * v0 2 + hstar 1 = 0 ∧ hstar 3 * v1 2 = 0`! -/
private theorem branch2B_v0_v1_rel (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    (hstar : Fin 6 → F) (skip : Fin 6)
    (hh2 : hstar ⟨2, by omega⟩ = 0) (hh4 : hstar ⟨4, by omega⟩ = 0) (hh5 : hstar ⟨5, by omega⟩ = 0)
    (hM7 : cardFin 11 (fun r => dotF hstar (p r) = 0) = 7)
    {idxS : Fin 5 → Fin 11} {g : Fin 5 → Fin 5 → F}
    (hidxS_S : ∀ m : Fin 5, dotF hstar (p (idxS m)) = 0)
    (hg_left : ∀ i j : Fin 5, dotF (g i) (proj5 skip (p (idxS j))) = if i = j then 1 else 0)
    (i1 i2 : Fin 5)
    (hdet : det45 (lift5 skip (g i1)) (lift5 skip (g i2)) ≠ 0) :
    hstar ⟨3, by omega⟩ * normV0 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ = 0 ∧
    hstar ⟨3, by omega⟩ * normV1 (lift5 skip (g i1)) (lift5 skip (g i2)) ⟨2, by omega⟩ = 0 := by
  let u1 := lift5 skip (g i1)
  let u2 := lift5 skip (g i2)
  let v0 := normV0 u1 u2
  let v1 := normV1 u1 u2
  have hi12 : i1 ≠ i2 := fun h => by
    subst h; apply hdet; unfold det45; rw [Field.mul_comm (u1 ⟨5, by omega⟩), Field.sub_self]
  have hidxS_inj : ∀ a b : Fin 5, idxS a = idxS b → a = b := fun a b heq => by
    apply Classical.byContradiction; intro hne
    have h1 := hg_left a a; simp only [↓reduceIte] at h1
    have h2' := hg_left a b; simp only [hne, ↓reduceIte] at h2'
    rw [heq] at h1; exact Field.one_ne_zero (h1.symm.trans h2')
  obtain ⟨_, ⟨hv0_4, hv0_5, hv1_4, hv1_5⟩, hv_B, hQ_all⟩ :=
    branch2_span_Q_zero C hstar skip hh4 hh5 hidxS_S hg_left i1 i2 hdet
  have hT_eq4 : cardFin 11 (fun r => dotF hstar (p r) ≠ 0) = 4 := by
    have hc : cardFin 11 (fun r => dotF hstar (p r) = 0) +
              cardFin 11 (fun r => dotF hstar (p r) ≠ 0) = 11 := cardFin_add_compl 11 _
    omega
  let sv0 : Fin 11 → F := fun t => shiftCoef hstar v0 (p t)
  let sv1 : Fin 11 → F := fun t => shiftCoef hstar v1 (p t)
  -- First prove there exist `t1, t2 ∈ T` with `sv0 t1 ≠ sv0 t2`!
  have hex_t12 : ∃ t1 t2 : Fin 11, dotF hstar (p t1) ≠ 0 ∧ dotF hstar (p t2) ≠ 0 ∧ sv0 t1 ≠ sv0 t2 := by
    obtain ⟨t1, ht1⟩ := exists_of_cardFin_pos (by omega : 0 < cardFin 11 (fun r => dotF hstar (p r) ≠ 0))
    apply Classical.byContradiction; intro hnone
    have hall : ∀ t : Fin 11, dotF hstar (p t) ≠ 0 → sv0 t = sv0 t1 := fun t ht =>
      Classical.byContradiction (fun hne => hnone ⟨t1, t, ht1, ht, Ne.symm hne⟩)
    let c : Fin 6 → F := fun a => v0 a + sv0 t1 * hstar a
    have hc4 : c ⟨4, by omega⟩ ≠ 0 := by
      dsimp only [c, v0, u1, u2]; rw [hv0_4, hh4, Field.mul_zero, Field.add_zero]; exact Field.one_ne_zero
    let b3 : Fin 11 → Prop := fun r => ∃ j : Fin 5, j ≠ i1 ∧ j ≠ i2 ∧ idxS j = r
    have hdisj : ∀ r, ¬ (b3 r ∧ dotF hstar (p r) ≠ 0) := by
      rintro r ⟨⟨j, _, _, rfl⟩, ht⟩; exact ht (hidxS_S j)
    have hsub : ∀ r, b3 r ∨ dotF hstar (p r) ≠ 0 → dotF c (p r) = 0 := by
      rintro r (⟨j, hj1, hj2, rfl⟩ | ht)
      · dsimp only [c, v0, u1, u2]; rw [dotF_add_left, dotF_scale_left, (hv_B j hj1 hj2).1, hidxS_S j, Field.mul_zero, Field.add_zero]
      · dsimp only [c]; rw [← hall r ht]; dsimp only [sv0, shiftCoef]
        rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc, Field.inv_mul_cancel ht,
            Field.mul_one, Field.add_neg_cancel]
    have hge3 : 3 ≤ cardFin 11 b3 := cardFin_three_basis5 hidxS_inj i1 i2 hi12
    have hm := cardFin_mono hsub
    rw [cardFin_or_disj _ _ hdisj, hT_eq4] at hm
    have hle5 := C.cap6 c (Or.inl hc4)
    omega
  obtain ⟨t1, t2, ht1, ht2, hsv_ne⟩ := hex_t12
  -- Subtract `Q123v_shift_h13` at `t1` and `t2`!
  have hprod0 : ∀ lam : F,
      (hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
       (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam) *
      ((sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam) = 0 := by
    intro lam
    have hq1 := hQ_all t1 ht1 lam
    have hq2 := hQ_all t2 ht2 lam
    rw [Q123v_shift_h13 _ _ _ hh2 hh4 hh5] at hq1 hq2
    have hdiff : Q123v (fun a => lam * v0 a + v1 a) +
        (-(Field.ofNat 2 * (lam * v0 ⟨5, by omega⟩ + v1 ⟨5, by omega⟩) *
           (hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩) +
            hstar ⟨1, by omega⟩ * (lam * v0 ⟨4, by omega⟩ + v1 ⟨4, by omega⟩)))) * (lam * sv0 t1 + sv1 t1) -
        (Q123v (fun a => lam * v0 a + v1 a) +
        (-(Field.ofNat 2 * (lam * v0 ⟨5, by omega⟩ + v1 ⟨5, by omega⟩) *
           (hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩) +
            hstar ⟨1, by omega⟩ * (lam * v0 ⟨4, by omega⟩ + v1 ⟨4, by omega⟩)))) * (lam * sv0 t2 + sv1 t2)) = 0 := by
      rw [hq1, hq2, Field.sub_self]
    dsimp only [v0, v1, u1, u2] at hdiff
    rw [hv0_4, hv0_5, hv1_4, hv1_5] at hdiff
    simp only [Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero] at hdiff
    -- Simplify `(Q + (-2 * L) * S1) - (Q + (-2 * L) * S2) = -(2 * L * (S1 - S2))`!
    have hfac : -(Field.ofNat 2 *
        ((hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
          (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam) *
         ((sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam))) = 0 := by
      have heq :
          Q123v (fun a => lam * v0 a + v1 a) +
            -(Field.ofNat 2 * (hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩) +
              hstar ⟨1, by omega⟩ * lam)) * (lam * sv0 t1 + sv1 t1) -
          (Q123v (fun a => lam * v0 a + v1 a) +
            -(Field.ofNat 2 * (hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩) +
              hstar ⟨1, by omega⟩ * lam)) * (lam * sv0 t2 + sv1 t2)) =
          -(Field.ofNat 2 *
            ((hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
              (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam) *
             ((sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam))) := by
        have hL1 : hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩) + hstar ⟨1, by omega⟩ * lam =
                   hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
                   (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam := by
          simp only [Field.left_distrib, Field.right_distrib]
          rw [show hstar ⟨3, by omega⟩ * (lam * v0 ⟨2, by omega⟩) = hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ * lam by ac_rfl]
          ac_rfl
        have hS : (lam * sv0 t1 + sv1 t1) - (lam * sv0 t2 + sv1 t2) =
                  (sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam := by
          simp only [Field.sub_eq_add_neg, Field.right_distrib, Field.neg_mul, Field.neg_add]
          rw [show lam * sv0 t1 = sv0 t1 * lam by ac_rfl, show lam * sv0 t2 = sv0 t2 * lam by ac_rfl]
          ac_rfl
        rw [hL1, ← hS]
        let Q := Q123v (fun a => lam * v0 a + v1 a)
        let L := hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ + (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam
        let S1 := lam * sv0 t1 + sv1 t1
        let S2 := lam * sv0 t2 + sv1 t2
        change (Q + -(Field.ofNat 2 * L) * S1) - (Q + -(Field.ofNat 2 * L) * S2) = -(Field.ofNat 2 * (L * (S1 - S2)))
        simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.mul_neg, Field.neg_mul, Field.neg_add, Field.neg_neg]
        have hr : Q + -(Field.ofNat 2 * L * S1) + (-Q + Field.ofNat 2 * L * S2) =
                  (Q + -Q) + (-(Field.ofNat 2 * L * S1) + Field.ofNat 2 * L * S2) := by ac_rfl
        rw [hr, Field.add_neg_cancel, Field.zero_add,
            show Field.ofNat 2 * (L * S1) = Field.ofNat 2 * L * S1 by ac_rfl,
            show Field.ofNat 2 * (L * S2) = Field.ofNat 2 * L * S2 by ac_rfl]
      rw [← heq]; exact hdiff
    have h2prod : Field.ofNat 2 *
        ((hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
          (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * lam) *
         ((sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam)) = 0 :=
      Field.neg_eq_zero_iff.mp hfac
    exact Field.mul_left_cancel h2 (by rw [Field.mul_zero]; exact h2prod)
  -- Pick 2 distinct elements from `fourElems F` avoiding the unique root of `(sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * lam = 0`!
  have hdsv : sv0 t1 - sv0 t2 ≠ 0 := fun h => hsv_ne (Field.eq_of_sub_eq_zero h)
  let bad : F := -((sv1 t1 - sv1 t2) * Field.inv (sv0 t1 - sv0 t2))
  obtain ⟨sub3, hsub_inj, hsub_bad⟩ := exists_sub_avoiding_one (fourElems F) (fourElems_inj h2 h3) bad
  have hlin0 : ∀ k : Fin 3,
      hstar ⟨3, by omega⟩ * v1 ⟨2, by omega⟩ +
      (hstar ⟨3, by omega⟩ * v0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) * fourElems F (sub3 k) = 0 := by
    intro k
    have hfac2 : (sv1 t1 - sv1 t2) + (sv0 t1 - sv0 t2) * fourElems F (sub3 k) ≠ 0 := by
      intro h0; apply hsub_bad k
      have h1 : (sv0 t1 - sv0 t2) * fourElems F (sub3 k) = -(sv1 t1 - sv1 t2) := Field.neg_unique h0
      have h2' := congrArg (fun z => z * Field.inv (sv0 t1 - sv0 t2)) h1
      rw [show (sv0 t1 - sv0 t2) * fourElems F (sub3 k) * Field.inv (sv0 t1 - sv0 t2) =
               ((sv0 t1 - sv0 t2) * Field.inv (sv0 t1 - sv0 t2)) * fourElems F (sub3 k) by ac_rfl,
          Field.mul_inv_cancel _ hdsv, Field.one_mul, Field.neg_mul] at h2'
      exact h2'
    exact Classical.byContradiction (fun h1 => Field.mul_ne_zero h1 hfac2 (hprod0 (fourElems F (sub3 k))))
  have hne01 : fourElems F (sub3 ⟨0, by omega⟩) ≠ fourElems F (sub3 ⟨1, by omega⟩) := fun heq => by
    have := congrArg Fin.val (hsub_inj ⟨0, by omega⟩ ⟨1, by omega⟩ (fourElems_inj h2 h3 _ _ heq))
    dsimp at this; omega
  have hboth := poly1_zero_of_two_roots hne01 (hlin0 ⟨0, by omega⟩) (hlin0 ⟨1, by omega⟩)
  exact ⟨hboth.2, hboth.1⟩

/-- **Branch 2 Contradiction (`d123_branch2_contra`):**
If SOME non-annihilator hyperplane holds `≥ 7` points of `p`, then `False`! -/
theorem d123_branch2_contra (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    (hB2 : ∃ c0 : Fin 6 → F, isNonAnn c0 ∧ 7 ≤ cardFin 11 (fun r => dotF c0 (p r) = 0)) :
    False := by
  -- 1. Pick maximal non-annihilator hyperplane `hstar0`!
  obtain ⟨hstar0, hna0, hmax0⟩ := exists_max_bounded
    (P := isNonAnn) (f := fun c => cardFin 11 (fun r => dotF c (p r) = 0)) 11
    (fun c _ => cardFin_le 11 _)
    (let ⟨c0, hc0, _⟩ := hB2; ⟨c0, hc0⟩)
  have hM_ge7 : 7 ≤ cardFin 11 (fun r => dotF hstar0 (p r) = 0) := by
    obtain ⟨c0, hc0, h7⟩ := hB2; exact Nat.le_trans h7 (hmax0 c0 hc0)
  have hM_le8 : cardFin 11 (fun r => dotF hstar0 (p r) = 0) ≤ 8 := capNonAnn C hna0
  have hh0_4 : hstar0 ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h => by
    have := C.cap6 hstar0 (Or.inl h); omega)
  have hh0_5 : hstar0 ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h => by
    have := C.cap6 hstar0 (Or.inr h); omega)
  have hh0_23 : ¬ (hstar0 ⟨2, by omega⟩ ≠ 0 ∧ hstar0 ⟨3, by omega⟩ ≠ 0) := fun ⟨h2', h3'⟩ => by
    have := C.cap5 hstar0 h2' h3'; omega
  -- Choose `skip ∈ {1, 2, 3}` with `hstar0 skip ≠ 0` and rescale `hstar` so `hstar skip = 1`!
  have hex_skip : ∃ skip : Fin 6,
      skip.val < 4 ∧ hstar0 skip ≠ 0 ∧ (∀ c : Fin 6 → F, c skip ≠ 0 → isNonAnn c) ∧
      ((hstar0 ⟨2, by omega⟩ ≠ 0 → skip = ⟨2, by omega⟩) ∧
       (hstar0 ⟨2, by omega⟩ = 0 → hstar0 ⟨3, by omega⟩ ≠ 0 → skip = ⟨3, by omega⟩) ∧
       (hstar0 ⟨2, by omega⟩ = 0 → hstar0 ⟨3, by omega⟩ = 0 → skip = ⟨1, by omega⟩)) := by
    by_cases a : hstar0 ⟨2, by omega⟩ ≠ 0
    · exact ⟨⟨2, by omega⟩, by dsimp; omega, a, fun c h => Or.inr (Or.inl h),
             ⟨fun _ => rfl, fun h0 _ => absurd h0 a, fun h0 _ => absurd h0 a⟩⟩
    · by_cases b : hstar0 ⟨3, by omega⟩ ≠ 0
      · exact ⟨⟨3, by omega⟩, by dsimp; omega, b, fun c h => Or.inr (Or.inr (Or.inl h)),
               ⟨fun h2' => absurd h2' a, fun _ _ => rfl, fun _ h30 => absurd h30 b⟩⟩
      · have h1 : hstar0 ⟨1, by omega⟩ ≠ 0 := by
          rcases hna0 with h1 | h2' | h3' | h4 | h5
          · exact h1
          · exact absurd h2' a
          · exact absurd h3' b
          · exact absurd h4 (fun x => x hh0_4)
          · exact absurd h5 (fun x => x hh0_5)
        exact ⟨⟨1, by omega⟩, by dsimp; omega, h1, fun c h => Or.inl h,
               ⟨fun h2' => absurd h2' a, fun _ h3' => absurd h3' b, fun _ _ => rfl⟩⟩
  obtain ⟨skip, hskip_lt4, hh0_skip, hskip_nonAnn, hskip_2A, hskip_2Bii, hskip_2Bi⟩ := hex_skip
  let hstar : Fin 6 → F := fun a => Field.inv (hstar0 skip) * hstar0 a
  have hh_skip : hstar skip = 1 := Field.inv_mul_cancel hh0_skip
  have hh4 : hstar ⟨4, by omega⟩ = 0 := by dsimp only [hstar]; rw [hh0_4, Field.mul_zero]
  have hh5 : hstar ⟨5, by omega⟩ = 0 := by dsimp only [hstar]; rw [hh0_5, Field.mul_zero]
  have hS_iff : ∀ r : Fin 11, dotF hstar (p r) = 0 ↔ dotF hstar0 (p r) = 0 := fun r => by
    dsimp only [hstar]; rw [dotF_scale_left]
    constructor
    · intro h; exact Field.mul_left_cancel (Field.inv_ne_zero hh0_skip) (by rw [Field.mul_zero]; exact h)
    · intro h; rw [h, Field.mul_zero]
  let M := cardFin 11 (fun r => dotF hstar (p r) = 0)
  have hM_eq : M = cardFin 11 (fun r => dotF hstar0 (p r) = 0) := cardFin_congr hS_iff
  have hM7 : 7 ≤ M := by omega
  have hM8 : M ≤ 8 := by omega
  have hmax : ∀ c : Fin 6 → F, isNonAnn c → cardFin 11 (fun r => dotF c (p r) = 0) ≤ M := fun c hc => by
    rw [hM_eq]; exact hmax0 c hc
  have hT_ge3 : 3 ≤ cardFin 11 (fun r => dotF hstar (p r) ≠ 0) := by
    have hc : cardFin 11 (fun r => dotF hstar (p r) = 0) +
              cardFin 11 (fun r => dotF hstar (p r) ≠ 0) = 11 := cardFin_add_compl 11 _
    omega
  -- 2. Prove `S` spans `F^5` via `proj5 skip`!
  have hS_spans : ∀ w : Fin 5 → F,
      (∀ r : Fin 11, dotF hstar (p r) = 0 → dotF w (proj5 skip (p r)) = 0) → ∀ i : Fin 5, w i = 0 := by
    intro w hw
    apply Classical.byContradiction; intro hne
    let u := lift5 skip w
    have hu_nz : ∃ a : Fin 6, u a ≠ 0 := by
      apply Classical.byContradiction; intro hnone; apply hne; intro i
      exact Classical.byContradiction (fun hi => hnone ⟨removeIdx skip i, by dsimp only [u]; rw [lift5_removeIdx]; exact hi⟩)
    have hu_S : ∀ r : Fin 11, dotF hstar (p r) = 0 → dotF u (p r) = 0 := fun r hr => by
      dsimp only [u]; rw [dotF_lift5]; exact hw r hr
    by_cases hna_u : isNonAnn u
    · obtain ⟨t0, ht0⟩ := exists_of_cardFin_pos (by omega : 0 < cardFin 11 (fun r => dotF hstar (p r) ≠ 0))
      let s0 : F := -(dotF u (p t0) * Field.inv (dotF hstar (p t0)))
      let c : Fin 6 → F := fun a => u a + s0 * hstar a
      have hc_na : isNonAnn c := by
        apply Classical.byContradiction; intro hnot
        have hs0 : s0 = 0 := by
          have hcskip : c skip = 0 := Classical.byContradiction (fun h => hnot (hskip_nonAnn c h))
          dsimp only [c, u] at hcskip; rw [lift5_skip, hh_skip, Field.zero_add, Field.mul_one] at hcskip
          exact hcskip
        have hcu : c = u := by funext a; dsimp only [c]; rw [hs0, Field.zero_mul, Field.add_zero]
        rw [hcu] at hnot; exact hnot hna_u
      have hc_t0 : dotF c (p t0) = 0 := by
        dsimp only [c, s0]; rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
          Field.inv_mul_cancel ht0, Field.mul_one, Field.add_neg_cancel]
      have hsp := cardFin_split_idx_of_true (P := fun r => dotF c (p r) = 0) hc_t0
      have hmono : M ≤ cardFin 11 (fun r => dotF c (p r) = 0 ∧ r ≠ t0) := by
        apply cardFin_mono; intro r hr
        refine ⟨by dsimp only [c]; rw [dotF_add_left, dotF_scale_left, hu_S r hr, hr, Field.mul_zero, Field.add_zero],
                fun heq => ht0 (heq ▸ hr)⟩
      have hleM := hmax c hc_na; omega
    · have hu_le9 := C.capAny u hu_nz
      have hcompl : cardFin 11 (fun r => dotF u (p r) = 0) +
                    cardFin 11 (fun r => dotF u (p r) ≠ 0) = 11 := cardFin_add_compl 11 _
      obtain ⟨t0, hut0⟩ := exists_of_cardFin_pos (by omega : 0 < cardFin 11 (fun r => dotF u (p r) ≠ 0))
      have ht0 : dotF hstar (p t0) ≠ 0 := fun hr => hut0 (hu_S t0 hr)
      let s0 : F := -(dotF u (p t0) * Field.inv (dotF hstar (p t0)))
      have hs0 : s0 ≠ 0 := fun hz =>
        Field.mul_ne_zero hut0 (Field.inv_ne_zero ht0) (Field.neg_eq_zero_iff.mp hz)
      let c : Fin 6 → F := fun a => u a + s0 * hstar a
      have hc_na : isNonAnn c := hskip_nonAnn c (by
        dsimp only [c, u]; rw [lift5_skip, hh_skip, Field.zero_add, Field.mul_one]; exact hs0)
      have hc_t0 : dotF c (p t0) = 0 := by
        dsimp only [c, s0]; rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
          Field.inv_mul_cancel ht0, Field.mul_one, Field.add_neg_cancel]
      have hsp := cardFin_split_idx_of_true (P := fun r => dotF c (p r) = 0) hc_t0
      have hmono : M ≤ cardFin 11 (fun r => dotF c (p r) = 0 ∧ r ≠ t0) := by
        apply cardFin_mono; intro r hr
        refine ⟨by dsimp only [c]; rw [dotF_add_left, dotF_scale_left, hu_S r hr, hr, Field.mul_zero, Field.add_zero],
                fun heq => ht0 (heq ▸ hr)⟩
      have hleM := hmax c hc_na; omega
  -- 3. Extract a 5-point basis `(idxS, g)` of `S`!
  obtain ⟨eS, heSP, heSinj, heSsurj⟩ := cardFin_enum 11 (fun r => dotF hstar (p r) = 0)
  have hS_spans_eS : ∀ w : Fin 5 → F,
      (∀ m : Fin M, finSum 5 (fun a => w a * proj5 skip (p (eS m)) a) = 0) → ∀ a, w a = 0 := by
    intro w hw; apply hS_spans; intro r hr
    obtain ⟨m, hm⟩ := heSsurj r hr; rw [← hm]; exact hw m
  obtain ⟨idxM, g, hg_left_raw, hg_right⟩ :=
    exists_basis_and_dual (fun m : Fin M => proj5 skip (p (eS m))) hS_spans_eS
  let idxS : Fin 5 → Fin 11 := fun k => eS (idxM k)
  have hidxS_S : ∀ k : Fin 5, dotF hstar (p (idxS k)) = 0 := fun k => heSP (idxM k)
  have hg_left : ∀ i j : Fin 5, dotF (g i) (proj5 skip (p (idxS j))) = if i = j then 1 else 0 := hg_left_raw
  have hidxS_inj : ∀ a b : Fin 5, idxS a = idxS b → a = b := fun a b heq => by
    apply Classical.byContradiction; intro hne
    have h1 := hg_left a a; simp only [↓reduceIte] at h1
    have h2' := hg_left a b; simp only [hne, ↓reduceIte] at h2'
    rw [heq] at h1; exact Field.one_ne_zero (h1.symm.trans h2')
  -- 4. Split into Case 2A (`hstar0 2 ≠ 0`) vs Case 2B (`hstar0 2 = 0`)!
  by_cases hcase2A : hstar0 ⟨2, by omega⟩ ≠ 0
  · -- **CASE 2A:** `skip = 2`, `hstar 2 = 1`, `hstar 3 = 0`, `hstar 4 = 0`, `hstar 5 = 0`!
    have hskip2 : skip = ⟨2, by omega⟩ := hskip_2A hcase2A
    have hh2 : hstar ⟨2, by omega⟩ = 1 := by rw [← hskip2]; exact hh_skip
    have hh3 : hstar ⟨3, by omega⟩ = 0 := by
      have h03 : hstar0 ⟨3, by omega⟩ = 0 := Classical.byContradiction (fun h => hh0_23 ⟨hcase2A, h⟩)
      dsimp only [hstar]; rw [h03, Field.mul_zero]
    obtain ⟨i1, i2, hdet⟩ := branch2_exists_det45 skip hskip_lt4 hg_right
    have hi12 : i1 ≠ i2 := fun h => by
      subst h; apply hdet; unfold det45; rw [Field.mul_comm (lift5 skip (g i1) ⟨5, by omega⟩), Field.sub_self]
    obtain ⟨⟨hv0_skip, hv1_skip⟩, ⟨hv0_4, hv0_5, hv1_4, hv1_5⟩, hv_B, hQ_all⟩ :=
      branch2_span_Q_zero C hstar skip hh4 hh5 hidxS_S hg_left i1 i2 hdet
    let v0 := normV0 (lift5 skip (g i1)) (lift5 skip (g i2))
    let v1 := normV1 (lift5 skip (g i1)) (lift5 skip (g i2))
    have hv0_2 : v0 ⟨2, by omega⟩ = 0 := by rw [← hskip2]; exact hv0_skip
    have hv1_2 : v1 ⟨2, by omega⟩ = 0 := by rw [← hskip2]; exact hv1_skip
    -- For EVERY `t ∈ T`, cubic coefficient `3 * sv0 t = 0` ⇒ `dotF v0 (p t) = 0`!
    have hv0_T : ∀ t : Fin 11, dotF hstar (p t) ≠ 0 → dotF v0 (p t) = 0 := by
      intro t ht
      let sv0 := shiftCoef hstar v0 (p t)
      let sv1 := shiftCoef hstar v1 (p t)
      let a0 : F := -(Field.ofNat 2 * v1 ⟨3, by omega⟩ * sv1)
      let a1 : F := -(Field.ofNat 2 * v1 ⟨1, by omega⟩) - Field.ofNat 2 * v1 ⟨3, by omega⟩ * sv0 -
                    (Field.ofNat 2 * v0 ⟨3, by omega⟩ + Field.ofNat 2 * hstar ⟨1, by omega⟩) * sv1
      let a2 : F := -(Field.ofNat 2 * v0 ⟨1, by omega⟩) + Field.ofNat 3 * sv1 -
                    (Field.ofNat 2 * v0 ⟨3, by omega⟩ + Field.ofNat 2 * hstar ⟨1, by omega⟩) * sv0
      let a3 : F := Field.ofNat 3 * sv0
      have hpoly : ∀ lam : F, a0 + a1 * lam + a2 * (lam * lam) + a3 * (lam * lam * lam) = 0 := by
        intro lam
        have hq := hQ_all t ht lam
        have hg2 : lam * v0 ⟨2, by omega⟩ + v1 ⟨2, by omega⟩ = 0 := by
          rw [hv0_2, hv1_2, Field.mul_zero, Field.add_zero]
        rw [Q123v_shift_h2 (fun a => lam * v0 a + v1 a) hstar (lam * sv0 + sv1) hg2 hh2 hh3 hh4 hh5] at hq
        dsimp only [v0, v1] at hq
        rw [hv0_4, hv0_5, hv1_4, hv1_5] at hq
        simp only [Field.mul_zero, Field.mul_one, Field.zero_add, Field.add_zero] at hq
        have heq : a0 + a1 * lam + a2 * (lam * lam) + a3 * (lam * lam * lam) =
            -(Field.ofNat 2 * (lam * v0 ⟨1, by omega⟩ + v1 ⟨1, by omega⟩) * lam) +
            (Field.ofNat 3 * lam * lam - Field.ofNat 2 * (lam * v0 ⟨3, by omega⟩ + v1 ⟨3, by omega⟩) -
             Field.ofNat 2 * hstar ⟨1, by omega⟩ * lam) * (lam * sv0 + sv1) := by
          dsimp only [a0, a1, a2, a3]
          simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.neg_mul, Field.neg_add]
          have e1 : Field.ofNat 2 * v1 ⟨3, by omega⟩ * sv0 * lam = Field.ofNat 2 * v1 ⟨3, by omega⟩ * (lam * sv0) := by ac_rfl
          have e2 : Field.ofNat 2 * v0 ⟨3, by omega⟩ * sv1 * lam = Field.ofNat 2 * (lam * v0 ⟨3, by omega⟩) * sv1 := by ac_rfl
          have e3 : Field.ofNat 2 * hstar ⟨1, by omega⟩ * sv1 * lam = Field.ofNat 2 * hstar ⟨1, by omega⟩ * lam * sv1 := by ac_rfl
          have e4 : Field.ofNat 2 * v0 ⟨1, by omega⟩ * (lam * lam) = Field.ofNat 2 * (lam * v0 ⟨1, by omega⟩) * lam := by ac_rfl
          have e5 : Field.ofNat 3 * sv1 * (lam * lam) = Field.ofNat 3 * lam * lam * sv1 := by ac_rfl
          have e6 : Field.ofNat 2 * v0 ⟨3, by omega⟩ * sv0 * (lam * lam) = Field.ofNat 2 * (lam * v0 ⟨3, by omega⟩) * (lam * sv0) := by ac_rfl
          have e7 : Field.ofNat 2 * hstar ⟨1, by omega⟩ * sv0 * (lam * lam) = Field.ofNat 2 * hstar ⟨1, by omega⟩ * lam * (lam * sv0) := by ac_rfl
          have e8 : Field.ofNat 3 * sv0 * (lam * lam * lam) = Field.ofNat 3 * lam * lam * (lam * sv0) := by ac_rfl
          rw [e1, e2, e3, e4, e5, e6, e7, e8]; ac_rfl
        rw [heq]; exact hq
      have hne := fun a b (hab : a.val ≠ b.val) =>
        fun heq => hab (congrArg Fin.val (fourElems_inj h2 h3 a b heq))
      have ha3 : a3 = 0 := (poly3_zero_of_four_roots
        (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega))
        (hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))
        (hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
        (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))
        (hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
        (hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
        (hpoly (fourElems F ⟨0, by omega⟩)) (hpoly (fourElems F ⟨1, by omega⟩))
        (hpoly (fourElems F ⟨2, by omega⟩)) (hpoly (fourElems F ⟨3, by omega⟩))).2.2.2
      have hsv0 : sv0 = 0 := Field.mul_left_cancel h3 (by rw [Field.mul_zero]; exact ha3)
      have hmul0 := Field.neg_eq_zero_iff.mp hsv0
      exact Classical.byContradiction (fun hnz => Field.mul_ne_zero hnz (Field.inv_ne_zero ht) hmul0)
    -- `v0` kills 3 basis points in `S` PLUS all `|T| ≥ 3` points of `T` ⇒ `6 ≤ |ker v0| ≤ 5`!
    let b3 : Fin 11 → Prop := fun r => ∃ j : Fin 5, j ≠ i1 ∧ j ≠ i2 ∧ idxS j = r
    have hdisj : ∀ r, ¬ (b3 r ∧ dotF hstar (p r) ≠ 0) := by
      rintro r ⟨⟨j, _, _, rfl⟩, ht⟩; exact ht (hidxS_S j)
    have hsub : ∀ r, b3 r ∨ dotF hstar (p r) ≠ 0 → dotF v0 (p r) = 0 := by
      rintro r (⟨j, hj1, hj2, rfl⟩ | ht); exact (hv_B j hj1 hj2).1; exact hv0_T r ht
    have hge3 : 3 ≤ cardFin 11 b3 := cardFin_three_basis5 hidxS_inj i1 i2 hi12
    have hm := cardFin_mono hsub
    rw [cardFin_or_disj _ _ hdisj] at hm
    have hle5 := C.cap6 v0 (Or.inl (by dsimp only [v0]; rw [hv0_4]; exact Field.one_ne_zero))
    omega
  · -- **CASE 2B:** `hstar0 2 = 0`, `hstar 2 = 0`, `hstar 4 = 0`, `hstar 5 = 0`!
    have hh0_2 : hstar0 ⟨2, by omega⟩ = 0 := Classical.byContradiction hcase2A
    have hh2 : hstar ⟨2, by omega⟩ = 0 := by dsimp only [hstar]; rw [hh0_2, Field.mul_zero]
    by_cases hcase2Bii : hstar0 ⟨3, by omega⟩ ≠ 0
    · -- **SUBCASE 2B-ii:** `skip = 3`, `hstar 3 = 1`, `M = 7`, `|T| = 4`!
      have hskip3 : skip = ⟨3, by omega⟩ := hskip_2Bii hh0_2 hcase2Bii
      have hh3 : hstar ⟨3, by omega⟩ = 1 := by rw [← hskip3]; exact hh_skip
      have hM_eq7 : M = 7 := by
        have hle7 := C.cap4_c3 hstar (by rw [hh3]; exact Field.one_ne_zero)
        omega
      have hT_eq4 : cardFin 11 (fun r => dotF hstar (p r) ≠ 0) = 4 := by
        have hc : cardFin 11 (fun r => dotF hstar (p r) = 0) +
                  cardFin 11 (fun r => dotF hstar (p r) ≠ 0) = 11 := cardFin_add_compl 11 _
        omega
      -- Universal relation for ANY 5-point basis `(idxS', g')` of `S`:
      -- every `i` with `(u'_i 4, u'_i 5) ≠ (0, 0)` satisfies `u'_i 2 + hstar 1 * u'_i 4 = 0`!
      have huniv : ∀ {idxS' : Fin 5 → Fin 11} {g' : Fin 5 → Fin 5 → F},
          (∀ m, dotF hstar (p (idxS' m)) = 0) →
          (∀ i j, dotF (g' i) (proj5 skip (p (idxS' j))) = if i = j then 1 else 0) →
          (∀ a b, finSum 5 (fun i => proj5 skip (p (idxS' i)) a * g' i b) = if a = b then 1 else 0) →
          ∀ i : Fin 5,
            (lift5 skip (g' i) ⟨4, by omega⟩ ≠ 0 ∨ lift5 skip (g' i) ⟨5, by omega⟩ ≠ 0) →
            lift5 skip (g' i) ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * lift5 skip (g' i) ⟨4, by omega⟩ = 0 := by
        intro idxS' g' hS' hgL' hgR' i hi45
        -- Find `j : Fin 5` with `det45 (lift5 skip (g' i)) (lift5 skip (g' j)) ≠ 0`!
        have h4' : ∀ m : Fin 5, lift5 skip (g' m) ⟨4, by omega⟩ = g' m ⟨3, by omega⟩ := fun m => by
          rw [← removeIdx_3_eq_4 skip hskip_lt4, lift5_removeIdx]
        have h5' : ∀ m : Fin 5, lift5 skip (g' m) ⟨5, by omega⟩ = g' m ⟨4, by omega⟩ := fun m => by
          rw [← removeIdx_4_eq_5 skip hskip_lt4, lift5_removeIdx]
        have hex_j : ∃ j : Fin 5, det45 (lift5 skip (g' i)) (lift5 skip (g' j)) ≠ 0 := by
          apply Classical.byContradiction; intro hnone
          have hall : ∀ j : Fin 5, g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩ = 0 :=
            fun j => Classical.byContradiction (fun h => hnone ⟨j, by unfold det45; rw [h4', h5', h4', h5']; exact h⟩)
          rcases hi45 with hi4 | hi5
          · rw [h4'] at hi4
            have hsum : finSum 5 (fun j => proj5 skip (p (idxS' j)) ⟨4, by omega⟩ *
                (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩)) = 0 := by
              rw [finSum_congr (fun j => by rw [hall j, Field.mul_zero]), finSum_const_zero]
            have hcalc : finSum 5 (fun j => proj5 skip (p (idxS' j)) ⟨4, by omega⟩ *
                (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩)) =
                g' i ⟨3, by omega⟩ := by
              have h1 : ∀ j, proj5 skip (p (idxS' j)) ⟨4, by omega⟩ *
                  (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) =
                  g' i ⟨3, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * g' j ⟨4, by omega⟩) -
                  g' i ⟨4, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) := fun j => by
                rw [Field.mul_sub,
                    show proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩) =
                         g' i ⟨3, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * g' j ⟨4, by omega⟩) by ac_rfl,
                    show proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * (g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) =
                         g' i ⟨4, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) by ac_rfl]
              rw [finSum_congr h1, finSum_sub, finSum_mul_left, finSum_mul_left,
                  hgR' ⟨4, by omega⟩ ⟨4, by omega⟩, hgR' ⟨4, by omega⟩ ⟨3, by omega⟩]
              simp only [↓reduceIte, show (⟨4, by omega⟩ : Fin 5) ≠ ⟨3, by omega⟩ by
                intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Field.mul_one, Field.mul_zero, Field.sub_zero]
            rw [hcalc] at hsum; exact hi4 hsum
          · rw [h5'] at hi5
            have hsum : finSum 5 (fun j => proj5 skip (p (idxS' j)) ⟨3, by omega⟩ *
                (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩)) = 0 := by
              rw [finSum_congr (fun j => by rw [hall j, Field.mul_zero]), finSum_const_zero]
            have hcalc : finSum 5 (fun j => proj5 skip (p (idxS' j)) ⟨3, by omega⟩ *
                (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩)) =
                -(g' i ⟨4, by omega⟩) := by
              have h1 : ∀ j, proj5 skip (p (idxS' j)) ⟨3, by omega⟩ *
                  (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩ - g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) =
                  g' i ⟨3, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * g' j ⟨4, by omega⟩) -
                  g' i ⟨4, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * g' j ⟨3, by omega⟩) := fun j => by
                rw [Field.mul_sub,
                    show proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * (g' i ⟨3, by omega⟩ * g' j ⟨4, by omega⟩) =
                         g' i ⟨3, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * g' j ⟨4, by omega⟩) by ac_rfl,
                    show proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * (g' i ⟨4, by omega⟩ * g' j ⟨3, by omega⟩) =
                         g' i ⟨4, by omega⟩ * (proj5 skip (p (idxS' j)) ⟨3, by omega⟩ * g' j ⟨3, by omega⟩) by ac_rfl]
              rw [finSum_congr h1, finSum_sub, finSum_mul_left, finSum_mul_left,
                  hgR' ⟨3, by omega⟩ ⟨4, by omega⟩, hgR' ⟨3, by omega⟩ ⟨3, by omega⟩]
              simp only [↓reduceIte, show (⟨3, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ by
                intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Field.mul_one, Field.mul_zero, Field.zero_sub]
            rw [hcalc] at hsum; exact hi5 (Field.neg_eq_zero_iff.mp hsum)
        obtain ⟨j, hdet'⟩ := hex_j
        obtain ⟨hv0r, hv1r⟩ := branch2B_v0_v1_rel h2 h3 C hstar skip hh2 hh4 hh5 hM_eq7 hS' hgL' i j hdet'
        rw [hh3, Field.one_mul] at hv0r hv1r
        let ui := lift5 skip (g' i); let uj := lift5 skip (g' j); let d' := det45 ui uj
        let v0' := normV0 ui uj
        let v1' := normV1 ui uj
        have hui2 : ui ⟨2, by omega⟩ = ui ⟨4, by omega⟩ * v0' ⟨2, by omega⟩ + ui ⟨5, by omega⟩ * v1' ⟨2, by omega⟩ := by
          dsimp only [v0', v1', normV0, normV1]
          have h1 : ui ⟨4, by omega⟩ * (Field.inv d' * (uj ⟨5, by omega⟩ * ui ⟨2, by omega⟩ - ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩)) +
                    ui ⟨5, by omega⟩ * (Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨2, by omega⟩ - uj ⟨4, by omega⟩ * ui ⟨2, by omega⟩)) =
                    (Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨5, by omega⟩ - ui ⟨5, by omega⟩ * uj ⟨4, by omega⟩)) * ui ⟨2, by omega⟩ := by
            simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.mul_neg, Field.neg_mul]
            have a1 : ui ⟨4, by omega⟩ * (Field.inv d' * (uj ⟨5, by omega⟩ * ui ⟨2, by omega⟩)) =
                      Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨5, by omega⟩) * ui ⟨2, by omega⟩ := by ac_rfl
            have a2 : ui ⟨4, by omega⟩ * (Field.inv d' * (ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩)) =
                      Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩) := by ac_rfl
            have a3 : ui ⟨5, by omega⟩ * (Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨2, by omega⟩)) =
                      Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩) := by ac_rfl
            have a4 : ui ⟨5, by omega⟩ * (Field.inv d' * (uj ⟨4, by omega⟩ * ui ⟨2, by omega⟩)) =
                      Field.inv d' * (ui ⟨5, by omega⟩ * uj ⟨4, by omega⟩) * ui ⟨2, by omega⟩ := by ac_rfl
            rw [a1, a2, a3, a4]
            have hr : Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨5, by omega⟩) * ui ⟨2, by omega⟩ +
                      -(Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩)) +
                      (Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩) +
                       -(Field.inv d' * (ui ⟨5, by omega⟩ * uj ⟨4, by omega⟩) * ui ⟨2, by omega⟩)) =
                      (Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨5, by omega⟩) * ui ⟨2, by omega⟩ +
                       -(Field.inv d' * (ui ⟨5, by omega⟩ * uj ⟨4, by omega⟩) * ui ⟨2, by omega⟩)) +
                      (Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩) +
                       -(Field.inv d' * (ui ⟨4, by omega⟩ * ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩))) := by ac_rfl
            rw [hr, Field.add_neg_cancel, Field.add_zero]
          change ui ⟨2, by omega⟩ =
            ui ⟨4, by omega⟩ * (Field.inv d' * (uj ⟨5, by omega⟩ * ui ⟨2, by omega⟩ - ui ⟨5, by omega⟩ * uj ⟨2, by omega⟩)) +
            ui ⟨5, by omega⟩ * (Field.inv d' * (ui ⟨4, by omega⟩ * uj ⟨2, by omega⟩ - uj ⟨4, by omega⟩ * ui ⟨2, by omega⟩))
          rw [h1]
          change ui ⟨2, by omega⟩ = (Field.inv d' * d') * ui ⟨2, by omega⟩
          rw [Field.inv_mul_cancel hdet', Field.one_mul]
        change ui ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * ui ⟨4, by omega⟩ = 0
        rw [hui2]
        dsimp only [v0', v1', ui, uj]
        rw [hv1r, Field.mul_zero, Field.add_zero,
            show lift5 skip (g' i) ⟨4, by omega⟩ * normV0 (lift5 skip (g' i)) (lift5 skip (g' j)) ⟨2, by omega⟩ +
                 hstar ⟨1, by omega⟩ * lift5 skip (g' i) ⟨4, by omega⟩ =
                 lift5 skip (g' i) ⟨4, by omega⟩ * (normV0 (lift5 skip (g' i)) (lift5 skip (g' j)) ⟨2, by omega⟩ + hstar ⟨1, by omega⟩) by
              rw [Field.left_distrib]; congr 1; ac_rfl,
            hv0r, Field.mul_zero]
      -- Find `k0 : Fin 5` with `u_{k0} 2 + hstar 1 * u_{k0} 4 ≠ 0`!
      have h2_idx : removeIdx skip ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.ext; rw [removeIdx_val, hskip3]; dsimp
      have hu_2 : ∀ m : Fin 5, lift5 skip (g m) ⟨2, by omega⟩ = g m ⟨2, by omega⟩ := fun m => by
        rw [← h2_idx, lift5_removeIdx]
      have hu_4 : ∀ m : Fin 5, lift5 skip (g m) ⟨4, by omega⟩ = g m ⟨3, by omega⟩ := fun m => by
        rw [← removeIdx_3_eq_4 skip hskip_lt4, lift5_removeIdx]
      have hex_k0 : ∃ k0 : Fin 5,
          lift5 skip (g k0) ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * lift5 skip (g k0) ⟨4, by omega⟩ ≠ 0 := by
        apply Classical.byContradiction; intro hnone
        have hall : ∀ m : Fin 5, g m ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * g m ⟨3, by omega⟩ = 0 :=
          fun m => Classical.byContradiction (fun h => hnone ⟨m, by rw [hu_2, hu_4]; exact h⟩)
        have hsum : finSum 5 (fun m => proj5 skip (p (idxS m)) ⟨2, by omega⟩ *
            (g m ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * g m ⟨3, by omega⟩)) = 0 := by
          rw [finSum_congr (fun m => by rw [hall m, Field.mul_zero]), finSum_const_zero]
        have hcalc : finSum 5 (fun m => proj5 skip (p (idxS m)) ⟨2, by omega⟩ *
            (g m ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * g m ⟨3, by omega⟩)) = 1 := by
          have h1 : ∀ m, proj5 skip (p (idxS m)) ⟨2, by omega⟩ *
              (g m ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * g m ⟨3, by omega⟩) =
              proj5 skip (p (idxS m)) ⟨2, by omega⟩ * g m ⟨2, by omega⟩ +
              hstar ⟨1, by omega⟩ * (proj5 skip (p (idxS m)) ⟨2, by omega⟩ * g m ⟨3, by omega⟩) := fun m => by
            rw [Field.left_distrib]; congr 1; ac_rfl
          rw [finSum_congr h1, finSum_add, finSum_mul_left,
              hg_right ⟨2, by omega⟩ ⟨2, by omega⟩, hg_right ⟨2, by omega⟩ ⟨3, by omega⟩]
          simp only [↓reduceIte, show (⟨2, by omega⟩ : Fin 5) ≠ ⟨3, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Field.mul_zero, Field.add_zero]
        rw [hcalc] at hsum; exact Field.one_ne_zero hsum
      obtain ⟨k0, hk0_nz⟩ := hex_k0
      let uk0 := lift5 skip (g k0)
      have huk0_4 : uk0 ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h =>
        hk0_nz (huniv hidxS_S hg_left hg_right k0 (Or.inl h)))
      have huk0_5 : uk0 ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h =>
        hk0_nz (huniv hidxS_S hg_left hg_right k0 (Or.inr h)))
      have huk0_2 : uk0 ⟨2, by omega⟩ ≠ 0 := by
        intro h0; apply hk0_nz; change uk0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * uk0 ⟨4, by omega⟩ = 0
        rw [h0, huk0_4, Field.mul_zero, Field.add_zero]
      have huk0_3 : uk0 ⟨3, by omega⟩ = 0 := by
        dsimp only [uk0]; rw [← hskip3, lift5_skip]
      -- Pick `i1` with `u_{i1} 4 ≠ 0`!
      obtain ⟨i1, _, hdet⟩ := branch2_exists_det45 skip hskip_lt4 hg_right
      have hui1_45 : lift5 skip (g i1) ⟨4, by omega⟩ ≠ 0 ∨ lift5 skip (g i1) ⟨5, by omega⟩ ≠ 0 := by
        have h := pi45_nz_of_det45 hdet (s := 1) (t := 0) (Or.inl Field.one_ne_zero)
        simpa [Field.one_mul, Field.zero_mul, Field.add_zero] using h
      let ui1 := lift5 skip (g i1)
      have hk0_ne_i1 : k0 ≠ i1 := fun h => by
        subst h; rcases hui1_45 with x | x; exact x huk0_4; exact x huk0_5
      have hui1_rel : ui1 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * ui1 ⟨4, by omega⟩ = 0 :=
        huniv hidxS_S hg_left hg_right i1 hui1_45
      -- For EVERY `y ∈ S \ B_S`, prove `dotF uk0 (p y) = 0` via `dual_basis_swap` in `F^5`!
      have huk0_remS : ∀ y : Fin 11, dotF hstar (p y) = 0 → (¬ ∃ m : Fin 5, idxS m = y) → dotF uk0 (p y) = 0 := by
        intro y hyS hyNB
        -- First `dotF ui1 (p y) ≠ 0` (else `ui1 + s • hstar` kills 4 basis pts + `y` + `t0` = 6 > 5)!
        have hui1_y : dotF ui1 (p y) ≠ 0 := by
          intro h0
          obtain ⟨t0, ht0⟩ := exists_of_cardFin_pos (by omega : 0 < cardFin 11 (fun r => dotF hstar (p r) ≠ 0))
          let s : F := -(dotF ui1 (p t0) * Field.inv (dotF hstar (p t0)))
          let c : Fin 6 → F := fun a => ui1 a + s * hstar a
          have hc45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0 := by
            rcases hui1_45 with h4 | h5
            · left; dsimp only [c]; rw [hh4, Field.mul_zero, Field.add_zero]; exact h4
            · right; dsimp only [c]; rw [hh5, Field.mul_zero, Field.add_zero]; exact h5
          let e6 : Fin 6 → Fin 11 := fun a =>
            if ha : a.val < 4 then idxS (removeIdx i1 ⟨a.val, ha⟩) else if a.val = 4 then y else t0
          have hge6 : 6 ≤ cardFin 11 (fun r => dotF c (p r) = 0) := by
            apply le_cardFin_of_inj _ e6
            · intro a; dsimp only [e6]
              by_cases ha : a.val < 4
              · simp only [ha, ↓reduceDIte]; dsimp only [c]
                rw [dotF_add_left, dotF_scale_left, hidxS_S _, Field.mul_zero, Field.add_zero]
                dsimp only [ui1]; rw [dotF_lift5, hg_left i1 _]; simp [Ne.symm (removeIdx_ne i1 _)]
              · simp only [ha, ↓reduceDIte]
                by_cases h4e : a.val = 4
                · simp only [h4e, ↓reduceIte]; dsimp only [c]
                  rw [dotF_add_left, dotF_scale_left, h0, hyS, Field.mul_zero, Field.add_zero]
                · simp only [h4e, ↓reduceIte]; dsimp only [c, s]
                  rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
                      Field.inv_mul_cancel ht0, Field.mul_one, Field.add_neg_cancel]
            · intro a1 a2 heq; dsimp only [e6] at heq
              by_cases h1 : a1.val < 4 <;> by_cases h2' : a2.val < 4
              · simp only [h1, h2', ↓reduceDIte] at heq
                exact Fin.ext (by have := congrArg Fin.val (removeIdx_inj i1 (hidxS_inj _ _ heq)); exact this)
              · simp only [h1, h2', ↓reduceDIte] at heq
                by_cases b2 : a2.val = 4
                · simp only [b2, ↓reduceIte] at heq; exact absurd ⟨_, heq⟩ hyNB
                · simp only [b2, ↓reduceIte] at heq; exact absurd (heq ▸ hidxS_S _) ht0
              · simp only [h1, h2', ↓reduceDIte] at heq
                by_cases b1 : a1.val = 4
                · simp only [b1, ↓reduceIte] at heq; exact absurd ⟨_, heq.symm⟩ hyNB
                · simp only [b1, ↓reduceIte] at heq; exact absurd (heq.symm ▸ hidxS_S _) ht0
              · simp only [h1, h2', ↓reduceDIte] at heq
                by_cases b1 : a1.val = 4 <;> by_cases b2 : a2.val = 4
                · exact Fin.ext (by omega)
                · simp only [b1, b2, ↓reduceIte] at heq; exact absurd (heq ▸ hyS) ht0
                · simp only [b1, b2, ↓reduceIte] at heq; exact absurd (heq.symm ▸ hyS) ht0
                · exact Fin.ext (by have := a1.isLt; have := a2.isLt; omega)
          have hle5 := C.cap6 c hc45; omega
        -- Swap `idxS i1 -> y` in `F^5`!
        have hα : dotF (g i1) (proj5 skip (p y)) ≠ 0 := by rw [← dotF_lift5]; exact hui1_y
        obtain ⟨hgL', hgR'⟩ := dual_basis_swap (p := fun r => proj5 skip (p r)) hg_left hg_right i1 y hα
        let α := dotF (g i1) (proj5 skip (p y))
        let idxS' : Fin 5 → Fin 11 := fun m => if m = i1 then y else idxS m
        let g' : Fin 5 → Fin 5 → F := fun m a =>
          if m = i1 then Field.inv α * g i1 a
          else g m a - (dotF (g m) (proj5 skip (p y)) * Field.inv α) * g i1 a
        have hS' : ∀ m, dotF hstar (p (idxS' m)) = 0 := fun m => by
          dsimp only [idxS']; by_cases hm : m = i1 <;> simp [hm, hyS, hidxS_S]
        let coef : F := dotF uk0 (p y) * Field.inv α
        have huk0' : ∀ a, lift5 skip (g' k0) a = uk0 a - coef * ui1 a := by
          intro a
          have hgk0 : g' k0 = fun b => g k0 b - coef * g i1 b := by
            funext b; dsimp only [g', coef, uk0]; simp only [hk0_ne_i1, ↓reduceIte, dotF_lift5]
          rw [hgk0]; dsimp only [lift5, uk0, ui1]
          by_cases h1 : a.val < skip.val
          · simp [h1]
          · by_cases h2' : a = skip
            · subst h2'; simp only [Nat.lt_irrefl, ↓reduceDIte, Field.mul_zero, Field.sub_self]
            · simp [h1, h2']
        have hrel' : lift5 skip (g' k0) ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * lift5 skip (g' k0) ⟨4, by omega⟩ ≠ 0 := by
          rw [huk0', huk0']
          have heq : uk0 ⟨2, by omega⟩ - coef * ui1 ⟨2, by omega⟩ +
                     hstar ⟨1, by omega⟩ * (uk0 ⟨4, by omega⟩ - coef * ui1 ⟨4, by omega⟩) =
                     (uk0 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * uk0 ⟨4, by omega⟩) -
                     coef * (ui1 ⟨2, by omega⟩ + hstar ⟨1, by omega⟩ * ui1 ⟨4, by omega⟩) := by
            simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.mul_neg, Field.neg_add]
            rw [show hstar ⟨1, by omega⟩ * (coef * ui1 ⟨4, by omega⟩) =
                     coef * (hstar ⟨1, by omega⟩ * ui1 ⟨4, by omega⟩) by ac_rfl]
            ac_rfl
          rw [heq, hui1_rel, Field.mul_zero, Field.sub_zero]; exact hk0_nz
        have hg'L : ∀ i j, dotF (g' i) (proj5 skip (p (idxS' j))) = if i = j then 1 else 0 := hgL'
        have hg'R : ∀ a b, finSum 5 (fun i => proj5 skip (p (idxS' i)) a * g' i b) = if a = b then 1 else 0 := hgR'
        have h40 : lift5 skip (g' k0) ⟨4, by omega⟩ = 0 := Classical.byContradiction (fun h =>
          hrel' (huniv hS' hg'L hg'R k0 (Or.inl h)))
        have h50 : lift5 skip (g' k0) ⟨5, by omega⟩ = 0 := Classical.byContradiction (fun h =>
          hrel' (huniv hS' hg'L hg'R k0 (Or.inr h)))
        have hcoef0 : coef = 0 := by
          rcases hui1_45 with h4 | h5
          · rw [huk0', huk0_4, Field.zero_sub] at h40
            exact Classical.byContradiction (fun hc => Field.mul_ne_zero hc h4 (Field.neg_eq_zero_iff.mp h40))
          · rw [huk0', huk0_5, Field.zero_sub] at h50
            exact Classical.byContradiction (fun hc => Field.mul_ne_zero hc h5 (Field.neg_eq_zero_iff.mp h50))
        exact Classical.byContradiction (fun hnz => Field.mul_ne_zero hnz (Field.inv_ne_zero hα) hcoef0)
      -- Count `6 ≤ cardFin 11 (S ∧ ker uk0)`!
      let b4 : Fin 11 → Prop := fun r => ∃ j : Fin 5, j ≠ k0 ∧ idxS j = r
      let remS : Fin 11 → Prop := fun r => dotF hstar (p r) = 0 ∧ ¬ ∃ m : Fin 5, idxS m = r
      have hremS_eq2 : cardFin 11 remS = 2 := by
        let inBS : Fin 11 → Prop := fun r => ∃ m : Fin 5, idxS m = r
        have hinBS_eq5 : cardFin 11 inBS = 5 := cardFin_inBasis idxS hidxS_inj
        have hdisj : ∀ r, ¬ (inBS r ∧ remS r) := by rintro r ⟨h1, _, h2'⟩; exact h2' h1
        have hiff : ∀ r, (inBS r ∨ remS r) ↔ dotF hstar (p r) = 0 := fun r => by
          constructor
          · rintro (⟨m, rfl⟩ | ⟨hs, _⟩); exact hidxS_S m; exact hs
          · intro hs; by_cases hm : inBS r; exact Or.inl hm; exact Or.inr ⟨hs, hm⟩
        have heq := cardFin_congr hiff
        rw [cardFin_or_disj _ _ hdisj, hinBS_eq5] at heq
        omega
      have hge6_S : 6 ≤ cardFin 11 (fun r => dotF hstar (p r) = 0 ∧ dotF uk0 (p r) = 0) := by
        have hdisj : ∀ r, ¬ (b4 r ∧ remS r) := by rintro r ⟨⟨j, _, rfl⟩, _, hnb⟩; exact hnb ⟨j, rfl⟩
        have hsub : ∀ r, b4 r ∨ remS r → dotF hstar (p r) = 0 ∧ dotF uk0 (p r) = 0 := by
          rintro r (⟨j, hjk, rfl⟩ | ⟨hs, hnb⟩)
          · refine ⟨hidxS_S j, ?_⟩
            dsimp only [uk0]; rw [dotF_lift5, hg_left k0 j]; simp [Ne.symm hjk]
          · exact ⟨hs, huk0_remS r hs hnb⟩
        have hge4 : 4 ≤ cardFin 11 b4 := cardFin_four_basis5 hidxS_inj k0
        have hm := cardFin_mono hsub
        rw [cardFin_or_disj _ _ hdisj, hremS_eq2] at hm
        omega
      -- Now `uk0` must vanish on ALL `t ∈ T` (else `uk0 + s • hstar` violates `C.cap5` ≤ 6)!
      have huk0_T : ∀ t : Fin 11, dotF hstar (p t) ≠ 0 → dotF uk0 (p t) = 0 := by
        intro t ht
        apply Classical.byContradiction; intro hut
        let s : F := -(dotF uk0 (p t) * Field.inv (dotF hstar (p t)))
        have hs : s ≠ 0 := fun hz =>
          Field.mul_ne_zero hut (Field.inv_ne_zero ht) (Field.neg_eq_zero_iff.mp hz)
        let c : Fin 6 → F := fun a => uk0 a + s * hstar a
        have hc2 : c ⟨2, by omega⟩ ≠ 0 := by
          dsimp only [c]; rw [hh2, Field.mul_zero, Field.add_zero]; exact huk0_2
        have hc3 : c ⟨3, by omega⟩ ≠ 0 := by
          dsimp only [c]; rw [huk0_3, hh3, Field.zero_add, Field.mul_one]; exact hs
        have hct : dotF c (p t) = 0 := by
          dsimp only [c, s]; rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
            Field.inv_mul_cancel ht, Field.mul_one, Field.add_neg_cancel]
        have hsp := cardFin_split_idx_of_true (P := fun r => dotF c (p r) = 0) hct
        have hmono : cardFin 11 (fun r => dotF hstar (p r) = 0 ∧ dotF uk0 (p r) = 0) ≤
                     cardFin 11 (fun r => dotF c (p r) = 0 ∧ r ≠ t) := by
          apply cardFin_mono; rintro r ⟨hs', hu'⟩
          exact ⟨by dsimp only [c]; rw [dotF_add_left, dotF_scale_left, hu', hs', Field.mul_zero, Field.add_zero],
                 fun heq => ht (heq ▸ hs')⟩
        have hle6 := C.cap5 c hc2 hc3
        omega
      -- Finally `10 ≤ |ker uk0| ≤ 8`!
      have hdisj : ∀ r, ¬ ((dotF hstar (p r) = 0 ∧ dotF uk0 (p r) = 0) ∧ dotF hstar (p r) ≠ 0) := by
        rintro r ⟨⟨h1, _⟩, h2'⟩; exact h2' h1
      have hsub : ∀ r, (dotF hstar (p r) = 0 ∧ dotF uk0 (p r) = 0) ∨ dotF hstar (p r) ≠ 0 → dotF uk0 (p r) = 0 := by
        rintro r (⟨_, hu⟩ | ht); exact hu; exact huk0_T r ht
      have hm := cardFin_mono hsub
      rw [cardFin_or_disj _ _ hdisj, hT_eq4] at hm
      have hle8 := C.cap3_c2 uk0 huk0_2
      omega
    · -- **SUBCASE 2B-i:** `skip = 1`, `hstar 1 = 1`, `hstar 2 = 0`, `hstar 3 = 0`, `M = 7`!
      have hh0_3 : hstar0 ⟨3, by omega⟩ = 0 := Classical.byContradiction hcase2Bii
      have hskip1 : skip = ⟨1, by omega⟩ := hskip_2Bi hh0_2 hh0_3
      have hh1 : hstar ⟨1, by omega⟩ = 1 := by rw [← hskip1]; exact hh_skip
      have hh3 : hstar ⟨3, by omega⟩ = 0 := by dsimp only [hstar]; rw [hh0_3, Field.mul_zero]
      have hM_eq7 : M = 7 := by
        have hle7 := C.cap4_c1 hstar hh2 (by rw [hh1]; exact Field.one_ne_zero)
        omega
      obtain ⟨i1, i2, hdet⟩ := branch2_exists_det45 skip hskip_lt4 hg_right
      have hrel := (branch2B_v0_v1_rel h2 h3 C hstar skip hh2 hh4 hh5 hM_eq7 hidxS_S hg_left i1 i2 hdet).1
      rw [hh3, hh1, Field.zero_mul, Field.zero_add] at hrel
      exact Field.one_ne_zero hrel

end Order6Branch2

end MonomialRank
