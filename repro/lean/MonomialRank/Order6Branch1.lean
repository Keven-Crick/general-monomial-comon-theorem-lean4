import MonomialRank.LinAlgExtras
import MonomialRank.CubicQ123

/-!
# Exact Tensor Rank of the First Asymmetric Order-6 Monomial `D_{1, 2, 3}` (`char ∉ {2, 3}`)

Pure-`Init` Lean `4.37.0` proof resolving Comon's conjecture for `D_{1, 2, 3}`
(order `6`, Waring rank `12`, cactus rank `6` — strictly `2×` cactus rank):
- **`monomial_123_rank_lb`:** Over EVERY field `F` with `char ∉ {2, 3}` (including `GF5`, `QRat`),
  `HasTensorRank (monomialTensor (d := 6) (exp3 1 2 3)) R → 12 ≤ R`.
- **`monomial_123_exact_rank_qrat`:** Over `QRat`,
  `R_{QRat}(D_{1, 2, 3}) = R^{sym}_{QRat}(D_{1, 2, 3}) = 12`.

Proof architecture (Pencil-of-Hyperplanes + Cubic Edge-Vanishing Criterion):
1. Construct an explicit 6-dimensional subspace of Mode-(0,1) bilinear forms `gOf6 A_star c`
   with an annihilator `A_star ∈ Ann(D_{1,2,3})` guaranteed nonzero on at least two distinct terms
   (using `slice0 2 (slice0 0 D_{1,2,3}) = D_{0,2,2}` of rank `≥ 3`), yielding `Caps123 F p`.
2. **Pencil Lemma (`d123_pencil_Q_zero`):** Whenever `det45 (f i) (f j) ≠ 0`, `Q123v` vanishes
   identically on `span(f i, f j)` via `Q123v_taylor` + `poly3_zero_of_four_roots`.
3. **Branch 1 (`d123_branch1_contra`):** If every non-annihilator hyperplane holds `≤ 6` points,
   quadratic basis-swapping gives `gradQ123 (f i1) · f k = 0` for all `k : Fin 6`, forcing
   `gradQ123 (f i1) = 0`, hence `f i1 4 = 0` by `gradQ123_zero_imp_c4_zero` — contradiction.
4. **Branch 2 (`d123_branch2_contra`):** A maximal non-annihilator hyperplane `H*` (`|S| ∈ {7, 8}`)
   is spanned by `S`, and all three cases (`h*_2 ≠ 0`, `h*_2 = h*_3 = 0`, `h*_2 = 0 ∧ h*_3 ≠ 0`)
   collapse via `Q123v_shift_h2` / `Q123v_shift_h13` and `dual_basis_swap` in `F^5`.
-/

namespace MonomialRank

section Order6Helpers

variable {F : Type} [Field F]

/-- Abstract caps structure for 11 points in `F^6` arising from a rank-11 decomposition of `D_{1,2,3}`. -/
structure Caps123 (F : Type) [Field F] (p : Fin 11 → Fin 6 → F) : Prop where
  cap7 : ∀ c : Fin 6 → F, c ⟨5, by omega⟩ ≠ 0 → Q123v c ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 4
  cap6 : ∀ c : Fin 6 → F, (c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0) →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 5
  cap5 : ∀ c : Fin 6 → F, c ⟨2, by omega⟩ ≠ 0 → c ⟨3, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 6
  cap4_c3 : ∀ c : Fin 6 → F, c ⟨3, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 7
  cap4_c1 : ∀ c : Fin 6 → F, c ⟨2, by omega⟩ = 0 → c ⟨1, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 7
  cap3_c2 : ∀ c : Fin 6 → F, c ⟨2, by omega⟩ ≠ 0 →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 8
  capAny : ∀ c : Fin 6 → F, (∃ a : Fin 6, c a ≠ 0) →
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 9

def isNonAnn (c : Fin 6 → F) : Prop :=
  c ⟨1, by omega⟩ ≠ 0 ∨ c ⟨2, by omega⟩ ≠ 0 ∨ c ⟨3, by omega⟩ ≠ 0 ∨
  c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0

def det45 (u v : Fin 6 → F) : F :=
  u ⟨4, by omega⟩ * v ⟨5, by omega⟩ - u ⟨5, by omega⟩ * v ⟨4, by omega⟩

theorem capNonAnn {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    {c : Fin 6 → F} (h : isNonAnn c) :
    cardFin 11 (fun r => dotF c (p r) = 0) ≤ 8 := by
  by_cases h2 : c ⟨2, by omega⟩ ≠ 0
  · exact C.cap3_c2 c h2
  · have h20 : c ⟨2, by omega⟩ = 0 := Classical.byContradiction h2
    rcases h with h1 | h2' | h3 | h4 | h5
    · exact Nat.le_trans (C.cap4_c1 c h20 h1) (by omega)
    · exact absurd h2' h2
    · exact Nat.le_trans (C.cap4_c3 c h3) (by omega)
    · exact Nat.le_trans (C.cap6 c (Or.inl h4)) (by omega)
    · exact Nat.le_trans (C.cap6 c (Or.inr h5)) (by omega)

theorem p_spans_F6 {p : Fin 11 → Fin 6 → F} (C : Caps123 F p) :
    ∀ c : Fin 6 → F, (∀ r : Fin 11, finSum 6 (fun a => c a * p r a) = 0) → ∀ a, c a = 0 := by
  intro c hc
  apply Classical.byContradiction; intro hne
  have hex : ∃ a : Fin 6, c a ≠ 0 := by
    apply Classical.byContradiction; intro h; apply hne; intro a
    exact Classical.byContradiction (fun ha => h ⟨a, ha⟩)
  have hle9 := C.capAny c hex
  have h11 : cardFin 11 (fun r => dotF c (p r) = 0) = 11 := by
    rw [cardFin_congr (Q := fun _ => True) (fun r => ⟨fun _ => trivial, fun _ => show dotF c (p r) = 0 from hc r⟩), cardFin_true]
  omega

/-- If `det45 u v ≠ 0`, every nonzero linear combination `s • u + t • v` has `(c 4, c 5) ≠ (0, 0)`. -/
theorem pi45_nz_of_det45 {u v : Fin 6 → F} (hd : det45 u v ≠ 0) {s t : F}
    (hst : s ≠ 0 ∨ t ≠ 0) :
    (s * u ⟨4, by omega⟩ + t * v ⟨4, by omega⟩ ≠ 0) ∨
    (s * u ⟨5, by omega⟩ + t * v ⟨5, by omega⟩ ≠ 0) := by
  apply Classical.byContradiction; intro hnone
  have h4 : s * u ⟨4, by omega⟩ + t * v ⟨4, by omega⟩ = 0 :=
    Classical.byContradiction (fun h => hnone (Or.inl h))
  have h5 : s * u ⟨5, by omega⟩ + t * v ⟨5, by omega⟩ = 0 :=
    Classical.byContradiction (fun h => hnone (Or.inr h))
  rcases hst with hs | ht
  · have hm : s * det45 u v = 0 := by
      unfold det45
      have hc : s * (u ⟨4, by omega⟩ * v ⟨5, by omega⟩ - u ⟨5, by omega⟩ * v ⟨4, by omega⟩) =
                (s * u ⟨4, by omega⟩ + t * v ⟨4, by omega⟩) * v ⟨5, by omega⟩ -
                (s * u ⟨5, by omega⟩ + t * v ⟨5, by omega⟩) * v ⟨4, by omega⟩ := by
        simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.right_distrib, Field.mul_neg, Field.neg_add]
        have a1 : s * (u ⟨4, by omega⟩ * v ⟨5, by omega⟩) = s * u ⟨4, by omega⟩ * v ⟨5, by omega⟩ := by ac_rfl
        have a2 : s * (u ⟨5, by omega⟩ * v ⟨4, by omega⟩) = s * u ⟨5, by omega⟩ * v ⟨4, by omega⟩ := by ac_rfl
        have a3 : t * v ⟨5, by omega⟩ * v ⟨4, by omega⟩ = t * v ⟨4, by omega⟩ * v ⟨5, by omega⟩ := by ac_rfl
        rw [a1, a2, a3]
        have hr : s * u ⟨4, by omega⟩ * v ⟨5, by omega⟩ + t * v ⟨4, by omega⟩ * v ⟨5, by omega⟩ +
                  (-(s * u ⟨5, by omega⟩ * v ⟨4, by omega⟩) + -(t * v ⟨4, by omega⟩ * v ⟨5, by omega⟩)) =
                  (s * u ⟨4, by omega⟩ * v ⟨5, by omega⟩ + -(s * u ⟨5, by omega⟩ * v ⟨4, by omega⟩)) +
                  (t * v ⟨4, by omega⟩ * v ⟨5, by omega⟩ + -(t * v ⟨4, by omega⟩ * v ⟨5, by omega⟩)) := by ac_rfl
        rw [hr, Field.add_neg_cancel, Field.add_zero]
      rw [hc, h4, h5, Field.zero_mul, Field.zero_mul, Field.sub_self]
    exact Field.mul_ne_zero hs hd hm
  · have hm : t * det45 u v = 0 := by
      unfold det45
      have hc : t * (u ⟨4, by omega⟩ * v ⟨5, by omega⟩ - u ⟨5, by omega⟩ * v ⟨4, by omega⟩) =
                u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩ + t * v ⟨5, by omega⟩) -
                u ⟨5, by omega⟩ * (s * u ⟨4, by omega⟩ + t * v ⟨4, by omega⟩) := by
        simp only [Field.sub_eq_add_neg, Field.left_distrib, Field.mul_neg, Field.neg_add]
        have a1 : t * (u ⟨4, by omega⟩ * v ⟨5, by omega⟩) = u ⟨4, by omega⟩ * (t * v ⟨5, by omega⟩) := by ac_rfl
        have a2 : t * (u ⟨5, by omega⟩ * v ⟨4, by omega⟩) = u ⟨5, by omega⟩ * (t * v ⟨4, by omega⟩) := by ac_rfl
        have a3 : u ⟨5, by omega⟩ * (s * u ⟨4, by omega⟩) = u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩) := by ac_rfl
        rw [a1, a2, a3]
        have hr : u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩) + u ⟨4, by omega⟩ * (t * v ⟨5, by omega⟩) +
                  (-(u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩)) + -(u ⟨5, by omega⟩ * (t * v ⟨4, by omega⟩))) =
                  (u ⟨4, by omega⟩ * (t * v ⟨5, by omega⟩) + -(u ⟨5, by omega⟩ * (t * v ⟨4, by omega⟩))) +
                  (u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩) + -(u ⟨4, by omega⟩ * (s * u ⟨5, by omega⟩))) := by ac_rfl
        rw [hr, Field.add_neg_cancel, Field.add_zero]
      rw [hc, h4, h5, Field.mul_zero, Field.mul_zero, Field.sub_self]
    exact Field.mul_ne_zero ht hd hm

/-- Non-basis points avoid `ker (f i)` whenever `(f i 4, f i 5) ≠ (0, 0)` (in `F^6`). -/
theorem d123_fi_nz_rem {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    {idx : Fin 6 → Fin 11} {f : Fin 6 → Fin 6 → F}
    (hf_left : ∀ i j : Fin 6, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (i : Fin 6) (h45 : f i ⟨4, by omega⟩ ≠ 0 ∨ f i ⟨5, by omega⟩ ≠ 0)
    (y : Fin 11) (hy : ¬ ∃ m : Fin 6, idx m = y) :
    dotF (f i) (p y) ≠ 0 := by
  intro h0
  have hidx_inj := basis_idx_inj hf_left
  let e6 : Fin 6 → Fin 11 := fun s =>
    if hs : s.val < 5 then idx (removeIdx i ⟨s.val, hs⟩) else y
  have hge6 : 6 ≤ cardFin 11 (fun r => dotF (f i) (p r) = 0) :=
    le_cardFin_of_inj (fun r => dotF (f i) (p r) = 0) e6
      (fun s => by
        dsimp only [e6]; by_cases hs : s.val < 5
        · simp only [hs, ↓reduceDIte]; rw [hf_left i _]; simp [Ne.symm (removeIdx_ne i _)]
        · simp only [hs, ↓reduceDIte]; exact h0)
      (fun s1 s2 heq => by
        dsimp only [e6] at heq; by_cases h1 : s1.val < 5 <;> by_cases h2 : s2.val < 5
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by have := congrArg Fin.val (removeIdx_inj i (hidx_inj _ _ heq)); exact this)
        · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd ⟨_, heq⟩ hy
        · simp only [h1, h2, ↓reduceDIte] at heq; exact absurd ⟨_, heq.symm⟩ hy
        · exact Fin.ext (by have := s1.isLt; have := s2.isLt; omega))
  have hle5 := C.cap6 (f i) h45
  omega

/-- Extract an injection `Fin 4 → Fin 6` avoiding `i` and `j` (`i ≠ j`). -/
theorem fin6_four_other (i j : Fin 6) (hij : i ≠ j) :
    ∃ e : Fin 4 → Fin 6,
      (∀ a b : Fin 4, e a = e b → a = b) ∧ (∀ a : Fin 4, e a ≠ i ∧ e a ≠ j) := by
  let j0 : Fin 5 :=
    if h : j.val < i.val then ⟨j.val, by have := i.isLt; omega⟩
    else ⟨j.val - 1, by have := j.isLt; have hne : j.val ≠ i.val := fun he => hij (Fin.ext he.symm); omega⟩
  have hj0 : removeIdx i j0 = j := by
    apply Fin.ext; rw [removeIdx_val]; dsimp only [j0]
    by_cases h : j.val < i.val
    · simp [h]
    · have hne : j.val ≠ i.val := fun he => hij (Fin.ext he.symm)
      have hnot : ¬ (j.val - 1 < i.val) := by omega
      simp [h, hnot]; omega
  refine ⟨fun a => removeIdx i (removeIdx j0 a), ?_, ?_⟩
  · intro a b hab; exact removeIdx_inj j0 (removeIdx_inj i hab)
  · intro a
    refine ⟨removeIdx_ne i _, fun h => ?_⟩
    rw [← hj0] at h
    exact removeIdx_ne j0 a (removeIdx_inj i h)

/-- Helper: if `c` kills the 4 basis points `{idx (e a)}` plus `y1 ≠ y2` outside `inB`, then `cardFin ≥ 6`. -/
theorem cardFin_ge6_of_4basis_2rem {idx : Fin 6 → Fin 11}
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (e : Fin 4 → Fin 6) (he_inj : ∀ a b, e a = e b → a = b)
    {P : Fin 11 → Prop} {y1 y2 : Fin 11} (hy1 : ¬ ∃ m, idx m = y1) (hy2 : ¬ ∃ m, idx m = y2)
    (hne : y1 ≠ y2) (hB : ∀ a, P (idx (e a))) (h1 : P y1) (h2 : P y2) :
    6 ≤ cardFin 11 P := by
  let g : Fin 6 → Fin 11 := fun s =>
    if h : s.val < 4 then idx (e ⟨s.val, h⟩) else if s.val = 4 then y1 else y2
  apply le_cardFin_of_inj P g
  · intro s; dsimp only [g]
    by_cases h4 : s.val < 4
    · simp only [h4, ↓reduceDIte]; exact hB _
    · simp only [h4, ↓reduceDIte]
      by_cases h4e : s.val = 4
      · simp only [h4e, ↓reduceIte]; exact h1
      · simp only [h4e, ↓reduceIte]; exact h2
  · intro s1 s2 heq; dsimp only [g] at heq
    by_cases a1 : s1.val < 4 <;> by_cases a2 : s2.val < 4
    · simp only [a1, a2, ↓reduceDIte] at heq
      have h := he_inj _ _ (hidx_inj _ _ heq)
      exact Fin.ext (by have := congrArg Fin.val h; exact this)
    · simp only [a1, a2, ↓reduceDIte] at heq
      by_cases b2 : s2.val = 4
      · simp only [b2, ↓reduceIte] at heq; exact absurd ⟨e ⟨s1.val, a1⟩, heq⟩ hy1
      · simp only [b2, ↓reduceIte] at heq; exact absurd ⟨e ⟨s1.val, a1⟩, heq⟩ hy2
    · simp only [a1, a2, ↓reduceDIte] at heq
      by_cases b1 : s1.val = 4
      · simp only [b1, ↓reduceIte] at heq; exact absurd ⟨e ⟨s2.val, a2⟩, heq.symm⟩ hy1
      · simp only [b1, ↓reduceIte] at heq; exact absurd ⟨e ⟨s2.val, a2⟩, heq.symm⟩ hy2
    · simp only [a1, a2, ↓reduceDIte] at heq
      by_cases b1 : s1.val = 4 <;> by_cases b2 : s2.val = 4
      · exact Fin.ext (by omega)
      · simp only [b1, b2, ↓reduceIte] at heq; exact absurd heq hne
      · simp only [b1, b2, ↓reduceIte] at heq; exact absurd heq.symm hne
      · exact Fin.ext (by have := s1.isLt; have := s2.isLt; omega)

/-- Helper: if `c` kills the 4 basis points `{idx (e a)}` plus `y` outside `inB`, then `cardFin ≥ 5`. -/
theorem cardFin_ge5_of_4basis_1rem {idx : Fin 6 → Fin 11}
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (e : Fin 4 → Fin 6) (he_inj : ∀ a b, e a = e b → a = b)
    {P : Fin 11 → Prop} {y : Fin 11} (hy : ¬ ∃ m, idx m = y)
    (hB : ∀ a, P (idx (e a))) (h1 : P y) :
    5 ≤ cardFin 11 P := by
  let g : Fin 5 → Fin 11 := fun s => if h : s.val < 4 then idx (e ⟨s.val, h⟩) else y
  apply le_cardFin_of_inj P g
  · intro s; dsimp only [g]
    by_cases h4 : s.val < 4
    · simp only [h4, ↓reduceDIte]; exact hB _
    · simp only [h4, ↓reduceDIte]; exact h1
  · intro s1 s2 heq; dsimp only [g] at heq
    by_cases a1 : s1.val < 4 <;> by_cases a2 : s2.val < 4
    · simp only [a1, a2, ↓reduceDIte] at heq
      have h := he_inj _ _ (hidx_inj _ _ heq)
      exact Fin.ext (by have := congrArg Fin.val h; exact this)
    · simp only [a1, a2, ↓reduceDIte] at heq; exact absurd ⟨e ⟨s1.val, a1⟩, heq⟩ hy
    · simp only [a1, a2, ↓reduceDIte] at heq; exact absurd ⟨e ⟨s2.val, a2⟩, heq.symm⟩ hy
    · exact Fin.ext (by have := s1.isLt; have := s2.isLt; omega)

/-- **Pencil Lemma (`d123_pencil_Q_zero`):**
Whenever `det45 (f i) (f j) ≠ 0`, `Q123v` vanishes identically on `span(f i, f j)`:
`Q123v (f i) = 0 ∧ dot6 (gradQ123 (f i)) (f j) = 0 ∧ dot6 (gradQ123 (f j)) (f i) = 0 ∧ Q123v (f j) = 0`. -/
theorem d123_pencil_Q_zero {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    {idx : Fin 6 → Fin 11} {f : Fin 6 → Fin 6 → F}
    (hf_left : ∀ i j : Fin 6, dotF (f i) (p (idx j)) = if i = j then 1 else 0)
    (i j : Fin 6) (hd : det45 (f i) (f j) ≠ 0) :
    Q123v (f i) = 0 ∧ dot6 (gradQ123 (f i)) (f j) = 0 ∧
    dot6 (gradQ123 (f j)) (f i) = 0 ∧ Q123v (f j) = 0 := by
  have hij : i ≠ j := fun h => by
    subst h; apply hd; unfold det45; rw [Field.mul_comm (f i ⟨5, by omega⟩), Field.sub_self]
  have hidx_inj := basis_idx_inj hf_left
  let inB : Fin 11 → Prop := fun r => ∃ m : Fin 6, idx m = r
  have hinB_eq6 : cardFin 11 inB = 6 := cardFin_inBasis idx hidx_inj
  have hnotB_eq5 : cardFin 11 (fun r => ¬ inB r) = 5 := by
    have hc := cardFin_add_compl 11 inB; omega
  have hfj45 : f j ⟨4, by omega⟩ ≠ 0 ∨ f j ⟨5, by omega⟩ ≠ 0 := by
    have h := pi45_nz_of_det45 hd (s := 0) (t := 1) (Or.inr Field.one_ne_zero)
    simpa [Field.zero_mul, Field.zero_add, Field.one_mul] using h
  obtain ⟨e4, he4_inj, he4_ne⟩ := fin6_four_other i j hij
  obtain ⟨eR, heRP, heRinj, _⟩ := cardFin_enum 11 (fun r => ¬ inB r)
  let tOf : Fin 11 → F := fun y => -(dotF (f i) (p y) * Field.inv (dotF (f j) (p y)))
  let cOf : Fin 11 → Fin 6 → F := fun y a => f i a + tOf y * f j a
  have hcOf_45 : ∀ y, (cOf y ⟨4, by omega⟩ ≠ 0 ∨ cOf y ⟨5, by omega⟩ ≠ 0) := fun y => by
    have h := pi45_nz_of_det45 hd (s := 1) (t := tOf y) (Or.inl Field.one_ne_zero)
    simpa [cOf, Field.one_mul] using h
  have hcOf_B : ∀ y (a : Fin 4), dotF (cOf y) (p (idx (e4 a))) = 0 := fun y a => by
    dsimp only [cOf]; rw [dotF_add_left, dotF_scale_left, hf_left i (e4 a), hf_left j (e4 a)]
    simp [Ne.symm (he4_ne a).1, Ne.symm (he4_ne a).2, Field.mul_zero, Field.add_zero]
  have hcOf_y : ∀ y, ¬ inB y → dotF (cOf y) (p y) = 0 := fun y hy => by
    have hfjy := d123_fi_nz_rem C hf_left j hfj45 y hy
    dsimp only [cOf, tOf]
    rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc, Field.inv_mul_cancel hfjy,
        Field.mul_one, Field.add_neg_cancel]
  -- Distinct `y1 ≠ y2` outside `inB` have `tOf y1 ≠ tOf y2`!
  have ht_inj : ∀ {y1 y2 : Fin 11}, ¬ inB y1 → ¬ inB y2 → y1 ≠ y2 → tOf y1 ≠ tOf y2 := by
    intro y1 y2 hy1 hy2 hne hteq
    have hky2 : dotF (cOf y1) (p y2) = 0 := by
      have heq : cOf y1 = cOf y2 := by funext a; dsimp only [cOf]; rw [hteq]
      rw [heq]; exact hcOf_y y2 hy2
    have hge6 := cardFin_ge6_of_4basis_2rem (P := fun r => dotF (cOf y1) (p r) = 0)
      hidx_inj e4 he4_inj hy1 hy2 hne (hcOf_B y1) (hcOf_y y1 hy1) hky2
    have hle5 := C.cap6 (cOf y1) (hcOf_45 y1)
    omega
  -- Map `Fin 5 → F` via `s ↦ tOf (eR ⟨s, _⟩)` is injective!
  let tv5 : Fin 5 → F := fun s => tOf (eR ⟨s.val, by omega⟩)
  have htv5_inj : ∀ s1 s2 : Fin 5, tv5 s1 = tv5 s2 → s1 = s2 := by
    intro s1 s2 heq
    apply Classical.byContradiction; intro hne
    have hneR : eR ⟨s1.val, by omega⟩ ≠ eR ⟨s2.val, by omega⟩ := fun h => by
      have hv := congrArg Fin.val (heRinj _ _ h); dsimp at hv; exact hne (Fin.ext hv)
    exact ht_inj (heRP _) (heRP _) hneR heq
  -- Pick 4 distinct indices `g : Fin 4 → Fin 5` avoiding the at-most-one root of `f i 5 + t * f j 5 = 0`!
  have hex4 : ∃ g : Fin 4 → Fin 5,
      (∀ a b : Fin 4, g a = g b → a = b) ∧
      (∀ a : Fin 4, f i ⟨5, by omega⟩ + tv5 (g a) * f j ⟨5, by omega⟩ ≠ 0) := by
    by_cases hfj5 : f j ⟨5, by omega⟩ = 0
    · have hfi5 : f i ⟨5, by omega⟩ ≠ 0 := fun h => by
        apply hd; unfold det45; rw [h, hfj5, Field.mul_zero, Field.zero_mul, Field.sub_self]
      refine ⟨fun a => a.castSucc, fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this), fun a => ?_⟩
      rw [hfj5, Field.mul_zero, Field.add_zero]; exact hfi5
    · let bad : F := -(f i ⟨5, by omega⟩ * Field.inv (f j ⟨5, by omega⟩))
      obtain ⟨g, hginj, hgbad⟩ := exists_sub_avoiding_one tv5 htv5_inj bad
      refine ⟨g, hginj, fun a h0 => hgbad a ?_⟩
      have h1 : tv5 (g a) * f j ⟨5, by omega⟩ = -(f i ⟨5, by omega⟩) := Field.neg_unique h0
      have h2 := congrArg (fun z => z * Field.inv (f j ⟨5, by omega⟩)) h1
      rw [Field.mul_assoc, Field.mul_inv_cancel _ hfj5, Field.mul_one, Field.neg_mul] at h2
      exact h2
  obtain ⟨g, hginj, hg5⟩ := hex4
  have hQ_zero : ∀ a : Fin 4, Q123v (fun k => f i k + tv5 (g a) * f j k) = 0 := by
    intro a
    let ya := eR ⟨(g a).val, by omega⟩
    have hge5 := cardFin_ge5_of_4basis_1rem (P := fun r => dotF (cOf ya) (p r) = 0)
      hidx_inj e4 he4_inj (heRP _) (hcOf_B ya) (hcOf_y ya (heRP _))
    apply Classical.byContradiction; intro hQnz
    have hle4 := C.cap7 (cOf ya) (hg5 a) hQnz
    omega
  let t0 := tv5 (g ⟨0, by omega⟩); let t1 := tv5 (g ⟨1, by omega⟩)
  let t2 := tv5 (g ⟨2, by omega⟩); let t3 := tv5 (g ⟨3, by omega⟩)
  have htne : ∀ a b : Fin 4, a.val ≠ b.val → tv5 (g a) ≠ tv5 (g b) := fun a b hne heq =>
    hne (congrArg Fin.val (hginj a b (htv5_inj _ _ heq)))
  have hz : ∀ a : Fin 4,
      Q123v (f i) + dot6 (gradQ123 (f i)) (f j) * tv5 (g a) +
      dot6 (gradQ123 (f j)) (f i) * (tv5 (g a) * tv5 (g a)) +
      Q123v (f j) * (tv5 (g a) * tv5 (g a) * tv5 (g a)) = 0 := fun a => by
    rw [← Q123v_taylor (f i) (f j) (tv5 (g a))]; exact hQ_zero a
  exact poly3_zero_of_four_roots
    (htne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega))
    (htne ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))
    (htne ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
    (htne ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))
    (htne ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
    (htne ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
    (hz ⟨0, by omega⟩) (hz ⟨1, by omega⟩) (hz ⟨2, by omega⟩) (hz ⟨3, by omega⟩)

/-- **Branch 1 Contradiction (`d123_branch1_contra`):**
If every non-annihilator hyperplane holds at most `6` points of `p`, then `False`! -/
theorem d123_branch1_contra (h2 : Field.ofNat (F := F) 2 ≠ 0) (h3 : Field.ofNat (F := F) 3 ≠ 0)
    {p : Fin 11 → Fin 6 → F} (C : Caps123 F p)
    (hB1 : ∀ c : Fin 6 → F, isNonAnn c → cardFin 11 (fun r => dotF c (p r) = 0) ≤ 6) :
    False := by
  obtain ⟨idx, f, hf_left_raw, hf_right⟩ := exists_basis_and_dual p (p_spans_F6 C)
  have hf_left : ∀ i j : Fin 6, dotF (f i) (p (idx j)) = if i = j then 1 else 0 := hf_left_raw
  have hidx_inj := basis_idx_inj hf_left
  let inB : Fin 11 → Prop := fun r => ∃ m : Fin 6, idx m = r
  have hinB_eq6 : cardFin 11 inB = 6 := cardFin_inBasis idx hidx_inj
  have hnotB_eq5 : cardFin 11 (fun r => ¬ inB r) = 5 := by
    have hc := cardFin_add_compl 11 inB; omega
  -- Pick `i1` with `f i1 4 ≠ 0`
  have hex_i1 : ∃ i1 : Fin 6, f i1 ⟨4, by omega⟩ ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i : Fin 6, f i ⟨4, by omega⟩ = 0 := fun i => Classical.byContradiction (fun h => hnone ⟨i, h⟩)
    have hd := hf_right ⟨4, by omega⟩ ⟨4, by omega⟩; simp only [↓reduceIte] at hd
    rw [finSum_congr (fun i => by rw [hall i, Field.mul_zero]), finSum_const_zero] at hd
    exact Field.one_ne_zero hd.symm
  obtain ⟨i1, hfi1_4⟩ := hex_i1
  -- Pick `i2` with `det45 (f i1) (f i2) ≠ 0`
  have hex_i2 : ∃ i2 : Fin 6, det45 (f i1) (f i2) ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ j : Fin 6, f i1 ⟨4, by omega⟩ * f j ⟨5, by omega⟩ - f i1 ⟨5, by omega⟩ * f j ⟨4, by omega⟩ = 0 :=
      fun j => Classical.byContradiction (fun h => hnone ⟨j, h⟩)
    have hsum : finSum 6 (fun j => p (idx j) ⟨5, by omega⟩ *
        (f i1 ⟨4, by omega⟩ * f j ⟨5, by omega⟩ - f i1 ⟨5, by omega⟩ * f j ⟨4, by omega⟩)) = 0 := by
      rw [finSum_congr (fun j => by rw [hall j, Field.mul_zero]), finSum_const_zero]
    have hcalc : finSum 6 (fun j => p (idx j) ⟨5, by omega⟩ *
        (f i1 ⟨4, by omega⟩ * f j ⟨5, by omega⟩ - f i1 ⟨5, by omega⟩ * f j ⟨4, by omega⟩)) =
        f i1 ⟨4, by omega⟩ := by
      have h1 : ∀ j : Fin 6, p (idx j) ⟨5, by omega⟩ *
          (f i1 ⟨4, by omega⟩ * f j ⟨5, by omega⟩ - f i1 ⟨5, by omega⟩ * f j ⟨4, by omega⟩) =
          f i1 ⟨4, by omega⟩ * (p (idx j) ⟨5, by omega⟩ * f j ⟨5, by omega⟩) -
          f i1 ⟨5, by omega⟩ * (p (idx j) ⟨5, by omega⟩ * f j ⟨4, by omega⟩) := fun j => by
        rw [Field.mul_sub]; congr 1 <;> ac_rfl
      rw [finSum_congr h1, finSum_sub, finSum_mul_left, finSum_mul_left,
          hf_right ⟨5, by omega⟩ ⟨5, by omega⟩, hf_right ⟨5, by omega⟩ ⟨4, by omega⟩]
      simp only [↓reduceIte, show (⟨5, by omega⟩ : Fin 6) ≠ ⟨4, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega,
        Field.mul_one, Field.mul_zero, Field.sub_zero]
    rw [hcalc] at hsum; exact hfi1_4 hsum
  obtain ⟨i2, hdet12⟩ := hex_i2
  have hi12 : i1 ≠ i2 := fun h => by
    subst h; apply hdet12; unfold det45; rw [Field.mul_comm (f i1 ⟨5, by omega⟩), Field.sub_self]
  obtain ⟨hQi1, hgi1_i2, hgi2_i1, hQi2⟩ := d123_pencil_Q_zero C hf_left i1 i2 hdet12
  have hfi2_45 : f i2 ⟨4, by omega⟩ ≠ 0 ∨ f i2 ⟨5, by omega⟩ ≠ 0 := by
    have h := pi45_nz_of_det45 hdet12 (s := 0) (t := 1) (Or.inr Field.one_ne_zero)
    simpa [Field.zero_mul, Field.zero_add, Field.one_mul] using h
  -- Prove `dot6 (gradQ123 (f i1)) (f k) = 0` for ALL `k : Fin 6`!
  have hall_grad : ∀ k : Fin 6, dot6 (gradQ123 (f i1)) (f k) = 0 := by
    intro k
    by_cases hdk : det45 (f i1) (f k) ≠ 0
    · exact (d123_pencil_Q_zero C hf_left i1 k hdk).2.1
    · have hdk0 : det45 (f i1) (f k) = 0 := Classical.byContradiction hdk
      let rho : F := f k ⟨4, by omega⟩ * Field.inv (f i1 ⟨4, by omega⟩)
      let h : Fin 6 → F := fun a => f k a - rho * f i1 a
      have hh4 : h ⟨4, by omega⟩ = 0 := by
        dsimp only [h, rho]; rw [Field.mul_assoc, Field.inv_mul_cancel hfi1_4, Field.mul_one, Field.sub_self]
      have hh5 : h ⟨5, by omega⟩ = 0 := by
        dsimp only [h, rho]
        apply Field.mul_left_cancel hfi1_4
        rw [Field.mul_zero, Field.mul_sub,
            show f i1 ⟨4, by omega⟩ * (f k ⟨4, by omega⟩ * Field.inv (f i1 ⟨4, by omega⟩) * f i1 ⟨5, by omega⟩) =
                 (f i1 ⟨4, by omega⟩ * Field.inv (f i1 ⟨4, by omega⟩)) * (f i1 ⟨5, by omega⟩ * f k ⟨4, by omega⟩) by ac_rfl,
            Field.mul_inv_cancel _ hfi1_4, Field.one_mul]
        exact hdk0
      by_cases hna : isNonAnn h
      · -- `h` is non-annihilator ⇒ `cardFin 11 (dotF h (p ·) = 0) ≤ 6`, `k ≠ i1`, `k ≠ i2`!
        have hki1 : k ≠ i1 := fun heq => by
          subst heq
          have hrho1 : rho = 1 := Field.mul_inv_cancel _ hfi1_4
          have hz : ∀ a, h a = 0 := fun a => by dsimp only [h]; rw [hrho1, Field.one_mul, Field.sub_self]
          rcases hna with x | x | x | x | x <;> exact x (hz _)
        have hki2 : k ≠ i2 := fun heq => by subst heq; exact hdet12 hdk0
        obtain ⟨e4k, he4k_inj, he4k_ne⟩ := fin6_four_other i1 k (Ne.symm hki1)
        have hh_B : ∀ a : Fin 4, dotF h (p (idx (e4k a))) = 0 := fun a => by
          dsimp only [h]; rw [dotF_sub_left, dotF_scale_left, hf_left k (e4k a), hf_left i1 (e4k a)]
          simp [Ne.symm (he4k_ne a).1, Ne.symm (he4k_ne a).2, Field.mul_zero, Field.sub_self]
        -- At most 2 non-basis points lie in `ker h`, so `Good := ¬ inB ∧ dotF h ≠ 0` has `≥ 3` points!
        have hh_rem_le2 : cardFin 11 (fun r => ¬ inB r ∧ dotF h (p r) = 0) ≤ 2 := by
          have hle6 := hB1 h hna
          let bPred : Fin 11 → Prop := fun r => ∃ a : Fin 4, idx (e4k a) = r
          have hb_eq4 : cardFin 11 bPred = 4 :=
            cardFin_inBasis (fun a => idx (e4k a)) (fun a b heq => he4k_inj a b (hidx_inj _ _ heq))
          have hsub : ∀ r, bPred r ∨ (¬ inB r ∧ dotF h (p r) = 0) → dotF h (p r) = 0 := by
            rintro r (⟨a, rfl⟩ | ⟨_, h0⟩); exact hh_B a; exact h0
          have hdisj : ∀ r, ¬ (bPred r ∧ (¬ inB r ∧ dotF h (p r) = 0)) := by
            rintro r ⟨⟨a, rfl⟩, hnb, _⟩; exact hnb ⟨e4k a, rfl⟩
          have hm := cardFin_mono hsub
          rw [cardFin_or_disj _ _ hdisj, hb_eq4] at hm
          omega
        let Good : Fin 11 → Prop := fun y => ¬ inB y ∧ dotF h (p y) ≠ 0
        have hGood_ge3 : 3 ≤ cardFin 11 Good := by
          have hm := cardFin_mono (fun r (hnb : ¬ inB r) => by
            by_cases h0 : dotF h (p r) = 0; exact Or.inl ⟨hnb, h0⟩; exact Or.inr ⟨hnb, h0⟩ :
            ∀ r, ¬ inB r → (¬ inB r ∧ dotF h (p r) = 0) ∨ Good r)
          have ho := cardFin_or_le 11 (fun r => ¬ inB r ∧ dotF h (p r) = 0) Good
          omega
        obtain ⟨eG, heGP, heGinj, _⟩ := cardFin_enum 11 Good
        let mu : Fin 11 → F := fun y => -(dotF (f i1) (p y) * Field.inv (dotF (f i2) (p y)))
        -- For every `y ∈ Good`, swapping `idx i2 -> y` proves `gradQ123 (f i1 + mu y • f i2) · f k = 0`!
        have hquad_y : ∀ y : Fin 11, Good y →
            dot6 (gradQ123 (f i1)) (f k) +
            dot6 (HQ123 (f i1) (f i2)) (f k) * mu y +
            dot6 (gradQ123 (f i2)) (f k) * (mu y * mu y) = 0 := by
          intro y ⟨hnb, hhy⟩
          have hα2 := d123_fi_nz_rem C hf_left i2 hfi2_45 y hnb
          obtain ⟨hf'_left, _⟩ := dual_basis_swap hf_left hf_right i2 y hα2
          let α2 := dotF (f i2) (p y)
          let idx' : Fin 6 → Fin 11 := fun m => if m = i2 then y else idx m
          let f' : Fin 6 → Fin 6 → F := fun m a =>
            if m = i2 then Field.inv α2 * f i2 a
            else f m a - (dotF (f m) (p y) * Field.inv α2) * f i2 a
          let nu : F := -(dotF (f k) (p y) * Field.inv α2)
          have hf'i1 : f' i1 = fun a => f i1 a + mu y * f i2 a := by
            funext a; dsimp only [f', mu, α2]
            simp only [hi12, ↓reduceIte, Field.sub_eq_add_neg, Field.neg_mul]
          have hf'k : f' k = fun a => f k a + nu * f i2 a := by
            funext a; dsimp only [f', nu, α2]
            simp only [hki2, ↓reduceIte, Field.sub_eq_add_neg, Field.neg_mul]
          have hdet' : det45 (f' i1) (f' k) ≠ 0 := by
            rw [hf'i1, hf'k]
            -- Compute `det45 (f i1 + mu • f i2) (f k + nu • f i2) = (nu - rho * mu) * det45 (f i1) (f i2)`!
            have hcoef : nu - rho * mu y = -(dotF h (p y) * Field.inv α2) := by
              dsimp only [nu, mu, h, α2, rho]
              rw [dotF_sub_left, dotF_scale_left, Field.sub_mul, Field.neg_sub, Field.sub_eq_add_neg,
                  Field.sub_eq_add_neg, Field.mul_neg, Field.neg_neg, Field.mul_assoc]
              ac_rfl
            have hfk4 : f k ⟨4, by omega⟩ = rho * f i1 ⟨4, by omega⟩ := Field.eq_of_sub_eq_zero hh4
            have hfk5 : f k ⟨5, by omega⟩ = rho * f i1 ⟨5, by omega⟩ := Field.eq_of_sub_eq_zero hh5
            have hdet_eq : det45 (fun a => f i1 a + mu y * f i2 a) (fun a => f k a + nu * f i2 a) =
                           (nu - rho * mu y) * det45 (f i1) (f i2) := by
              unfold det45; dsimp only
              rw [hfk4, hfk5]
              let u4 := f i1 ⟨4, by omega⟩; let u5 := f i1 ⟨5, by omega⟩
              let v4 := f i2 ⟨4, by omega⟩; let v5 := f i2 ⟨5, by omega⟩
              change (u4 + mu y * v4) * (rho * u5 + nu * v5) - (u5 + mu y * v5) * (rho * u4 + nu * v4) =
                     (nu - rho * mu y) * (u4 * v5 - u5 * v4)
              have hL : (u4 + mu y * v4) * (rho * u5 + nu * v5) =
                  (u4 * (rho * u5) + u4 * (nu * v5)) + (mu y * v4 * (rho * u5) + mu y * v4 * (nu * v5)) := by
                rw [Field.right_distrib, Field.left_distrib, Field.left_distrib]
              have hR : (u5 + mu y * v5) * (rho * u4 + nu * v4) =
                  (u5 * (rho * u4) + u5 * (nu * v4)) + (mu y * v5 * (rho * u4) + mu y * v5 * (nu * v4)) := by
                rw [Field.right_distrib, Field.left_distrib, Field.left_distrib]
              have hRHS : (nu - rho * mu y) * (u4 * v5 - u5 * v4) =
                  (nu * (u4 * v5) + -(nu * (u5 * v4))) + (-(rho * mu y * (u4 * v5)) + rho * mu y * (u5 * v4)) := by
                simp only [Field.sub_eq_add_neg, Field.right_distrib, Field.left_distrib,
                           Field.mul_neg, Field.neg_mul, Field.neg_add, Field.neg_neg]; ac_rfl
              rw [hL, hR, hRHS, Field.sub_eq_add_neg, Field.neg_add, Field.neg_add, Field.neg_add]
              have c1 : u4 * (rho * u5) = u5 * (rho * u4) := by ac_rfl
              have c2 : mu y * v4 * (nu * v5) = mu y * v5 * (nu * v4) := by ac_rfl
              have c3 : u4 * (nu * v5) = nu * (u4 * v5) := by ac_rfl
              have c4 : mu y * v4 * (rho * u5) = rho * mu y * (u5 * v4) := by ac_rfl
              have c5 : u5 * (nu * v4) = nu * (u5 * v4) := by ac_rfl
              have c6 : mu y * v5 * (rho * u4) = rho * mu y * (u4 * v5) := by ac_rfl
              rw [c1, c2, c3, c4, c5, c6]
              have hrearr :
                  (u5 * (rho * u4) + nu * (u4 * v5)) + (rho * mu y * (u5 * v4) + mu y * v5 * (nu * v4)) +
                  ((-(u5 * (rho * u4)) + -(nu * (u5 * v4))) + (-(rho * mu y * (u4 * v5)) + -(mu y * v5 * (nu * v4)))) =
                  (nu * (u4 * v5) + -(nu * (u5 * v4))) + (-(rho * mu y * (u4 * v5)) + rho * mu y * (u5 * v4)) +
                  ((u5 * (rho * u4) + -(u5 * (rho * u4))) + (mu y * v5 * (nu * v4) + -(mu y * v5 * (nu * v4)))) := by ac_rfl
              rw [hrearr, Field.add_neg_cancel, Field.add_neg_cancel, Field.add_zero, Field.add_zero]
            rw [hdet_eq, hcoef]
            exact Field.mul_ne_zero (fun hz => Field.mul_ne_zero hhy (Field.inv_ne_zero hα2) (Field.neg_eq_zero_iff.mp hz)) hdet12
          have hf'_left' : ∀ i j : Fin 6, dotF (f' i) (p (idx' j)) = if i = j then 1 else 0 := hf'_left
          have hpen := (d123_pencil_Q_zero C hf'_left' i1 k hdet').2.1
          rw [hf'i1, hf'k] at hpen
          -- Also `dot6 (gradQ123 (f i1 + mu y • f i2)) (f i2) = 0`!
          have hgi2_zero : dot6 (gradQ123 (fun a => f i1 a + mu y * f i2 a)) (f i2) = 0 := by
            unfold dot6
            have hpt : ∀ a : Fin 6, gradQ123 (fun j => f i1 j + mu y * f i2 j) a * f i2 a =
                gradQ123 (f i1) a * f i2 a + (HQ123 (f i1) (f i2) a * f i2 a) * mu y +
                (gradQ123 (f i2) a * f i2 a) * (mu y * mu y) := fun a => by
              rw [gradQ123_taylor, Field.right_distrib, Field.right_distrib,
                  show HQ123 (f i1) (f i2) a * mu y * f i2 a = HQ123 (f i1) (f i2) a * f i2 a * mu y by ac_rfl,
                  show gradQ123 (f i2) a * (mu y * mu y) * f i2 a = gradQ123 (f i2) a * f i2 a * (mu y * mu y) by ac_rfl]
            rw [finSum_congr hpt, finSum_add, finSum_add, finSum_mul_right, finSum_mul_right]
            change dot6 (gradQ123 (f i1)) (f i2) + dot6 (HQ123 (f i1) (f i2)) (f i2) * mu y +
                   dot6 (gradQ123 (f i2)) (f i2) * (mu y * mu y) = 0
            rw [hgi1_i2, HQ123_dot_right, hgi2_i1, gradQ123_euler, hQi2,
                Field.mul_zero, Field.zero_mul, Field.mul_zero, Field.zero_mul, Field.add_zero, Field.add_zero]
          -- Subtract `nu * hgi2_zero` from `hpen`!
          have hgk_zero : dot6 (gradQ123 (fun a => f i1 a + mu y * f i2 a)) (f k) = 0 := by
            have hsplit : dot6 (gradQ123 (fun a => f i1 a + mu y * f i2 a)) (fun a => f k a + nu * f i2 a) =
                          dot6 (gradQ123 (fun a => f i1 a + mu y * f i2 a)) (f k) +
                          nu * dot6 (gradQ123 (fun a => f i1 a + mu y * f i2 a)) (f i2) := by
              unfold dot6
              have hpt : ∀ a : Fin 6,
                  gradQ123 (fun j => f i1 j + mu y * f i2 j) a * (f k a + nu * f i2 a) =
                  gradQ123 (fun j => f i1 j + mu y * f i2 j) a * f k a +
                  nu * (gradQ123 (fun j => f i1 j + mu y * f i2 j) a * f i2 a) := fun a => by
                rw [Field.left_distrib]; congr 1; ac_rfl
              rw [finSum_congr hpt, finSum_add, finSum_mul_left]
            rw [hsplit, hgi2_zero, Field.mul_zero, Field.add_zero] at hpen
            exact hpen
          -- Expand `hgk_zero` via `gradQ123_taylor`!
          unfold dot6 at hgk_zero ⊢
          have hpt : ∀ a : Fin 6, gradQ123 (fun j => f i1 j + mu y * f i2 j) a * f k a =
              gradQ123 (f i1) a * f k a + (HQ123 (f i1) (f i2) a * f k a) * mu y +
              (gradQ123 (f i2) a * f k a) * (mu y * mu y) := fun a => by
            rw [gradQ123_taylor, Field.right_distrib, Field.right_distrib,
                show HQ123 (f i1) (f i2) a * mu y * f k a = HQ123 (f i1) (f i2) a * f k a * mu y by ac_rfl,
                show gradQ123 (f i2) a * (mu y * mu y) * f k a = gradQ123 (f i2) a * f k a * (mu y * mu y) by ac_rfl]
          rw [finSum_congr hpt, finSum_add, finSum_add, finSum_mul_right, finSum_mul_right] at hgk_zero
          exact hgk_zero
        -- Distinct `y1 ≠ y2` outside `inB` have `mu y1 ≠ mu y2`!
        obtain ⟨e4_12, he4_12_inj, he4_12_ne⟩ := fin6_four_other i1 i2 hi12
        have hmu_inj : ∀ {y1 y2 : Fin 11}, ¬ inB y1 → ¬ inB y2 → y1 ≠ y2 → mu y1 ≠ mu y2 := by
          intro y1 y2 hy1 hy2 hne hmeq
          let c := fun a => f i1 a + mu y1 * f i2 a
          have hc45 : c ⟨4, by omega⟩ ≠ 0 ∨ c ⟨5, by omega⟩ ≠ 0 := by
            have h := pi45_nz_of_det45 hdet12 (s := 1) (t := mu y1) (Or.inl Field.one_ne_zero)
            simpa [c, Field.one_mul] using h
          have hcB : ∀ a : Fin 4, dotF c (p (idx (e4_12 a))) = 0 := fun a => by
            dsimp only [c]; rw [dotF_add_left, dotF_scale_left, hf_left i1 (e4_12 a), hf_left i2 (e4_12 a)]
            simp [Ne.symm (he4_12_ne a).1, Ne.symm (he4_12_ne a).2, Field.mul_zero, Field.add_zero]
          have hcy1 : dotF c (p y1) = 0 := by
            have hα := d123_fi_nz_rem C hf_left i2 hfi2_45 y1 hy1
            dsimp only [c, mu]; rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
              Field.inv_mul_cancel hα, Field.mul_one, Field.add_neg_cancel]
          have hcy2 : dotF c (p y2) = 0 := by
            have hα := d123_fi_nz_rem C hf_left i2 hfi2_45 y2 hy2
            have hceq : c = fun a => f i1 a + mu y2 * f i2 a := by funext a; dsimp only [c]; rw [hmeq]
            rw [hceq]; dsimp only [mu]; rw [dotF_add_left, dotF_scale_left, Field.neg_mul, Field.mul_assoc,
              Field.inv_mul_cancel hα, Field.mul_one, Field.add_neg_cancel]
          have hge6 := cardFin_ge6_of_4basis_2rem (P := fun r => dotF c (p r) = 0)
            hidx_inj e4_12 he4_12_inj hy1 hy2 hne hcB hcy1 hcy2
          have hle5 := C.cap6 c hc45
          omega
        let y0 := eG ⟨0, by omega⟩; let y1 := eG ⟨1, by omega⟩; let y2 := eG ⟨2, by omega⟩
        have hy01 : y0 ≠ y1 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
        have hy02 : y0 ≠ y2 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
        have hy12 : y1 ≠ y2 := fun h => by have := congrArg Fin.val (heGinj _ _ h); dsimp at this; omega
        exact (poly2_zero_of_three_roots
          (hmu_inj (heGP _).1 (heGP _).1 hy01)
          (hmu_inj (heGP _).1 (heGP _).1 hy02)
          (hmu_inj (heGP _).1 (heGP _).1 hy12)
          (hquad_y y0 (heGP _)) (hquad_y y1 (heGP _)) (hquad_y y2 (heGP _))).1
      · -- `¬ isNonAnn h` ⇒ `∀ a ∈ {1..5}, f k a = rho * f i1 a` ⇒ `gradQ123 (f i1) · f k = rho * 3 * Q123v (f i1) = 0`!
        have hh1 : h ⟨1, by omega⟩ = 0 := Classical.byContradiction (fun x => hna (Or.inl x))
        have hh2 : h ⟨2, by omega⟩ = 0 := Classical.byContradiction (fun x => hna (Or.inr (Or.inl x)))
        have hh3 : h ⟨3, by omega⟩ = 0 := Classical.byContradiction (fun x => hna (Or.inr (Or.inr (Or.inl x))))
        have hpt : ∀ a : Fin 6, gradQ123 (f i1) a * f k a = rho * (gradQ123 (f i1) a * f i1 a) := by
          intro a; rcases a with ⟨av, _⟩; match av with
          | 0 => simp [gradQ123, Field.zero_mul, Field.mul_zero]
          | 1 => rw [Field.eq_of_sub_eq_zero hh1]; ac_rfl
          | 2 => rw [Field.eq_of_sub_eq_zero hh2]; ac_rfl
          | 3 => rw [Field.eq_of_sub_eq_zero hh3]; ac_rfl
          | 4 => rw [Field.eq_of_sub_eq_zero hh4]; ac_rfl
          | 5 => rw [Field.eq_of_sub_eq_zero hh5]; ac_rfl
        unfold dot6; rw [finSum_congr hpt, finSum_mul_left]
        change rho * dot6 (gradQ123 (f i1)) (f i1) = 0
        rw [gradQ123_euler, hQi1, Field.mul_zero, Field.mul_zero]
  -- Deduce `∀ a : Fin 6, gradQ123 (f i1) a = 0` from `hall_grad` + `hf_right`!
  have hgrad0 : ∀ a : Fin 6, gradQ123 (f i1) a = 0 := by
    intro a
    have hsum : finSum 6 (fun k => p (idx k) a * dot6 (gradQ123 (f i1)) (f k)) = 0 := by
      rw [finSum_congr (fun k => by rw [hall_grad k, Field.mul_zero]), finSum_const_zero]
    have hcalc : finSum 6 (fun k => p (idx k) a * dot6 (gradQ123 (f i1)) (f k)) = gradQ123 (f i1) a := by
      have h1 : ∀ k : Fin 6, p (idx k) a * dot6 (gradQ123 (f i1)) (f k) =
          finSum 6 (fun b => (p (idx k) a * f k b) * gradQ123 (f i1) b) := fun k => by
        unfold dot6; rw [← finSum_mul_left]; apply finSum_congr; intro b; ac_rfl
      rw [finSum_congr h1, finSum_swap]
      have h2 : ∀ b : Fin 6, finSum 6 (fun k => (p (idx k) a * f k b) * gradQ123 (f i1) b) =
          if b = a then gradQ123 (f i1) b else 0 := fun b => by
        rw [finSum_mul_right, hf_right a b]
        by_cases hba : b = a
        · subst hba; simp [Field.one_mul]
        · have hab : a ≠ b := Ne.symm hba; simp [hab, hba, Field.zero_mul]
      rw [finSum_congr h2, finSum_ite_eq 6 a (gradQ123 (f i1))]
    rw [hcalc] at hsum; exact hsum
  exact hfi1_4 (gradQ123_zero_imp_c4_zero h2 h3 (f i1) hgrad0)

/-- Projection `Fin 5 → Fin 6` skipping coordinate `skip : Fin 6`. -/
def proj5 (skip : Fin 6) (v : Fin 6 → F) : Fin 5 → F :=
  fun i => v (removeIdx skip i)

/-- Lift `Fin 5 → F` to `Fin 6 → F` with `0` at coordinate `skip : Fin 6`. -/
def lift5 (skip : Fin 6) (g : Fin 5 → F) : Fin 6 → F :=
  fun a =>
    if h1 : a.val < skip.val then g ⟨a.val, by have := skip.isLt; omega⟩
    else if h2 : a = skip then 0
    else g ⟨a.val - 1, by have := a.isLt; have hne : a.val ≠ skip.val := fun h => h2 (Fin.ext h); omega⟩

theorem lift5_skip (skip : Fin 6) (g : Fin 5 → F) : lift5 skip g skip = 0 := by
  unfold lift5; have hlt : ¬ (skip.val < skip.val) := Nat.lt_irrefl _; simp [hlt]

theorem lift5_removeIdx (skip : Fin 6) (g : Fin 5 → F) (i : Fin 5) :
    lift5 skip g (removeIdx skip i) = g i := by
  unfold lift5
  have hv := removeIdx_val skip i
  by_cases hi : i.val < skip.val
  · have hlt : (removeIdx skip i).val < skip.val := by rw [hv]; simp [hi]
    simp only [hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; rw [hv]; simp [hi]
  · have hnot : ¬ ((removeIdx skip i).val < skip.val) := by rw [hv]; simp [hi]; omega
    have hne : removeIdx skip i ≠ skip := removeIdx_ne skip i
    simp only [hnot, hne, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; rw [hv]; simp [hi]

theorem dotF_lift5 (skip : Fin 6) (g : Fin 5 → F) (v : Fin 6 → F) :
    dotF (lift5 skip g) v = dotF g (proj5 skip v) := by
  unfold dotF proj5
  rw [finSum_split_idx skip, lift5_skip, Field.zero_mul, Field.zero_add]
  apply finSum_congr; intro i; rw [lift5_removeIdx]


end Order6Helpers

end MonomialRank
