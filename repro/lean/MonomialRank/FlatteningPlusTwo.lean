import MonomialRank.Tensor

/-!
# Universal Characteristic-Free Upgraded Flattening `+2` Theorem (`even_flattening_plus_two`)

Pure-`Init` Lean `4.37.0` proof for `MonomialRank`:
Over EVERY field `F` (arbitrary characteristic) and every `k ≥ 2`, if a tensor
`T : Tensor F (k + k) n` satisfies:
1. Half-flattening submatrix `M α β := T (appendFin (Lidx α) (Ridx β))` (`m × m`) is injective;
2. `T` vanishes on `(e_p^*)^{\otimes k}` on both left and right halves;
3. `T` is symmetric under swapping mode `s1` and mode `s2` on `oneVar p s j` on both halves
   (NO full `W`-symmetry or `Sym^{2k}` assumption needed!);
4. `T` is nonzero at some `(oneVar p s j, β)` and some `(α, oneVar p s j)`;

then `HasTensorRank T R → m + 2 ≤ R`!

Immediate 4-line corollaries over EVERY field `F`:
- `perm4_rank_lb`: `R_F(D_{1,1,1,1}) ≥ 8`
- `monomial_112_rank_lb`: `R_F(D_{1,1,2}) ≥ 6`
- `monomial_13_rank_lb`: `R_F(D_{1,3}) ≥ 4`
- `monomial_222_rank_lb`: `R_F(D_{2,2,2}) ≥ 9`
-/

namespace MonomialRank

section AppendAndOneVar

variable {F : Type} [Field F]

/-- Concatenate `α : Fin k1 → Fin n` and `β : Fin k2 → Fin n` into `Fin (k1 + k2) → Fin n`. -/
def appendFin {k1 k2 n : Nat} (α : Fin k1 → Fin n) (β : Fin k2 → Fin n) : Fin (k1 + k2) → Fin n :=
  fun s =>
    if h : s.val < k1 then α ⟨s.val, h⟩
    else β ⟨s.val - k1, by have := s.isLt; omega⟩

theorem pureTensor_appendFin {k1 k2 n : Nat} (v : Fin (k1 + k2) → Fin n → F)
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

theorem countVal_appendFin {k1 k2 n : Nat} (α : Fin k1 → Fin n) (β : Fin k2 → Fin n) (i : Fin n) :
    countVal (appendFin α β) i = countVal α i + countVal β i := by
  induction k2 with
  | zero =>
    simp only [countVal, Nat.add_zero]
    have heq : appendFin α β = α := by
      funext s; unfold appendFin; simp
    rw [heq]
  | succ k2 ih =>
    have h1 : countVal (appendFin α β) i =
              countVal (fun s : Fin (k1 + k2) => appendFin α β s.castSucc) i +
              if appendFin α β ⟨k1 + k2, Nat.lt_succ_self (k1 + k2)⟩ = i then 1 else 0 := rfl
    have hinit : (fun s : Fin (k1 + k2) => appendFin α β s.castSucc) =
                 appendFin α (fun s : Fin k2 => β s.castSucc) := by
      funext s; unfold appendFin Fin.castSucc
      by_cases hs : s.val < k1 <;> simp [hs]
    have hlast : appendFin α β ⟨k1 + k2, Nat.lt_succ_self (k1 + k2)⟩ = β ⟨k2, Nat.lt_succ_self k2⟩ := by
      unfold appendFin
      have hnot : ¬ (k1 + k2 < k1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    rw [h1, hinit, hlast, ih (fun s => β s.castSucc)]
    simp only [countVal]
    omega

/-- Mode tuple equal to `p` everywhere except `j` at mode `s`. -/
def oneVar {k n : Nat} (p : Fin n) (s : Fin k) (j : Fin n) : Fin k → Fin n :=
  fun t => if t = s then j else p

theorem countVal_oneVar_same {k n : Nat} (p : Fin n) (s : Fin k) (j : Fin n) (hne : j ≠ p) :
    countVal (oneVar p s j) p = k - 1 := by
  rw [countVal_eq_cardFin]
  have hiff : ∀ t : Fin k, (oneVar p s j t = p) ↔ (t ≠ s) := by
    intro t; unfold oneVar
    by_cases ht : t = s
    · subst ht; simp [hne]
    · simp [ht]
  rw [cardFin_congr hiff]
  have hcomp := cardFin_add_compl k (fun t : Fin k => t = s)
  rw [cardFin_eq_singleton s] at hcomp
  have hneg : cardFin k (fun t : Fin k => t ≠ s) = cardFin k (fun t : Fin k => ¬ (t = s)) :=
    cardFin_congr (fun _ => Iff.rfl)
  rw [hneg]; omega

theorem oneVar_swapIdx {k n : Nat} (p : Fin n) (s1 s2 : Fin k) (j : Fin n) :
    oneVar p s2 j = fun t => oneVar p s1 j (swapIdx s1 s2 t) := by
  funext t; unfold oneVar swapIdx
  by_cases h1 : t = s1
  · subst h1
    by_cases h12 : t = s2
    · subst h12; simp
    · have h21 : s2 ≠ t := Ne.symm h12; simp [h12, h21]
  · by_cases h2 : t = s2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Swapping two left modes leaves `monomialTensor a (appendFin (oneVar p s j) β)` invariant. -/
theorem monomialTensor_appendFin_oneVar_sym_L {k n : Nat} (a : Fin n → Nat)
    (p : Fin n) (s1 s2 : Fin k) (j : Fin n) (β : Fin k → Fin n) :
    monomialTensor (F := F) a (appendFin (oneVar p s1 j) β) =
    monomialTensor (F := F) a (appendFin (oneVar p s2 j) β) := by
  let p1 : Fin (k + k) := ⟨s1.val, Nat.lt_of_lt_of_le s1.isLt (Nat.le_add_right k k)⟩
  let p2 : Fin (k + k) := ⟨s2.val, Nat.lt_of_lt_of_le s2.isLt (Nat.le_add_right k k)⟩
  have hswap : appendFin (oneVar p s2 j) β = fun t => appendFin (oneVar p s1 j) β (swapIdx p1 p2 t) := by
    funext t; unfold appendFin swapIdx
    by_cases ht : t.val < k
    · by_cases h1 : t = p1
      · subst h1
        have hlt2 : p2.val < k := s2.isLt
        simp only [ht, hlt2, ↓reduceDIte, ↓reduceIte]
        unfold oneVar
        by_cases hs : s1 = s2
        · subst hs; simp [p1, p2]
        · have hne1 : (⟨p1.val, ht⟩ : Fin k) ≠ s2 := fun h => hs (Fin.ext (congrArg Fin.val h))
          have hne2 : (⟨p2.val, hlt2⟩ : Fin k) ≠ s1 := fun h => hs (Fin.ext (congrArg Fin.val h)).symm
          simp [hne1, hne2]
      · by_cases h2 : t = p2
        · subst h2
          have hlt1 : p1.val < k := s1.isLt
          simp only [ht, hlt1, h1, ↓reduceDIte, ↓reduceIte]
          unfold oneVar
          have heq1 : (⟨p2.val, ht⟩ : Fin k) = s2 := Fin.ext rfl
          have heq2 : (⟨p1.val, hlt1⟩ : Fin k) = s1 := Fin.ext rfl
          simp [heq1, heq2]
        · simp only [ht, h1, h2, ↓reduceDIte, ↓reduceIte]
          unfold oneVar
          have hne1 : (⟨t.val, ht⟩ : Fin k) ≠ s1 := fun h => h1 (Fin.ext (by have := congrArg Fin.val h; exact this))
          have hne2 : (⟨t.val, ht⟩ : Fin k) ≠ s2 := fun h => h2 (Fin.ext (by have := congrArg Fin.val h; exact this))
          simp [hne1, hne2]
    · have h1 : t ≠ p1 := fun h => ht (by rw [h]; exact s1.isLt)
      have h2 : t ≠ p2 := fun h => ht (by rw [h]; exact s2.isLt)
      simp [ht, h1, h2]
  rw [hswap, monomialTensor_swapIdx]

/-- Swapping two right modes leaves `monomialTensor a (appendFin α (oneVar p s j))` invariant. -/
theorem monomialTensor_appendFin_oneVar_sym_R {k n : Nat} (a : Fin n → Nat)
    (α : Fin k → Fin n) (p : Fin n) (s1 s2 : Fin k) (j : Fin n) :
    monomialTensor (F := F) a (appendFin α (oneVar p s1 j)) =
    monomialTensor (F := F) a (appendFin α (oneVar p s2 j)) := by
  let p1 : Fin (k + k) := ⟨k + s1.val, Nat.add_lt_add_left s1.isLt k⟩
  let p2 : Fin (k + k) := ⟨k + s2.val, Nat.add_lt_add_left s2.isLt k⟩
  have hswap : appendFin α (oneVar p s2 j) = fun t => appendFin α (oneVar p s1 j) (swapIdx p1 p2 t) := by
    funext t; unfold appendFin swapIdx
    by_cases ht : t.val < k
    · have h1 : t ≠ p1 := fun h => by have hv := congrArg Fin.val h; dsimp [p1] at hv; omega
      have h2 : t ≠ p2 := fun h => by have hv := congrArg Fin.val h; dsimp [p2] at hv; omega
      simp [ht, h1, h2]
    · by_cases h1 : t = p1
      · subst h1
        have hnot2 : ¬ (p2.val < k) := by dsimp [p2]; omega
        simp only [ht, hnot2, ↓reduceDIte, ↓reduceIte]
        unfold oneVar
        by_cases hs : s1 = s2
        · subst hs; simp [p1, p2]
        · have hne1 : (⟨p1.val - k, by have := p1.isLt; omega⟩ : Fin k) ≠ s2 :=
            fun h => hs (Fin.ext (by have := congrArg Fin.val h; dsimp [p1] at this; omega))
          have hne2 : (⟨p2.val - k, by have := p2.isLt; omega⟩ : Fin k) ≠ s1 :=
            fun h => hs (Fin.ext (by have := congrArg Fin.val h; dsimp [p2] at this; omega)).symm
          simp [hne1, hne2]
      · by_cases h2 : t = p2
        · subst h2
          have hnot1 : ¬ (p1.val < k) := by dsimp [p1]; omega
          simp only [ht, hnot1, h1, ↓reduceDIte, ↓reduceIte]
          unfold oneVar
          have heq1 : (⟨p2.val - k, by have := p2.isLt; omega⟩ : Fin k) = s2 :=
            Fin.ext (by dsimp [p2]; omega)
          have heq2 : (⟨p1.val - k, by have := p1.isLt; omega⟩ : Fin k) = s1 :=
            Fin.ext (by dsimp [p1]; omega)
          simp [heq1, heq2]
        · simp only [ht, h1, h2, ↓reduceDIte, ↓reduceIte]
          unfold oneVar
          have hne1 : (⟨t.val - k, by have := t.isLt; omega⟩ : Fin k) ≠ s1 :=
            fun h => h1 (Fin.ext (by have := congrArg Fin.val h; dsimp [p1] at *; omega))
          have hne2 : (⟨t.val - k, by have := t.isLt; omega⟩ : Fin k) ≠ s2 :=
            fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp [p2] at *; omega))
          simp [hne1, hne2]
  rw [hswap, monomialTensor_swapIdx]

/-- **4-Line Rank-1 Micro-Lemma (`rank1_oneVar_zero_of_ann`):**
For `k ≥ 2`, if a rank-1 tensor `L = pureTensor v` vanishes at `const p` AND is invariant across
all modes on `oneVar p s j`, then `L (oneVar p s j) = 0` for EVERY `s` and EVERY `j`! -/
theorem rank1_oneVar_zero_of_ann {k n : Nat} (hk : 2 ≤ k) (p : Fin n) (v : Fin k → Fin n → F)
    (h0 : pureTensor v (fun _ => p) = 0)
    (hsym : ∀ s1 s2 : Fin k, ∀ j : Fin n, pureTensor v (oneVar p s1 j) = pureTensor v (oneVar p s2 j)) :
    ∀ (s : Fin k) (j : Fin n), pureTensor v (oneVar p s j) = 0 := by
  unfold pureTensor at h0
  rw [finProd_eq_zero_iff] at h0
  obtain ⟨s0, hs0⟩ := h0
  let s1 : Fin k := if s0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : s0 ≠ s1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [s1] at hv
    by_cases h0s : s0.val = 0 <;> simp [h0s] at hv <;> omega
  intro s j
  rw [hsym s s1 j]
  unfold pureTensor
  apply finProd_eq_zero_of_exists (j := s0)
  unfold oneVar
  simp [hne, hs0]

end AppendAndOneVar

/-! ## Upgraded Flattening `+2` Theorem (`even_flattening_plus_two`) -/

section FlatteningPlusTwo

variable {F : Type} [Field F]

/-- **Universal Characteristic-Free Upgraded Flattening `+2` Theorem (`even_flattening_plus_two`):**
Over EVERY field `F` and every `k ≥ 2`, any order-`2k` tensor `T` with an injective `m × m`
half-flattening submatrix `T (Lidx α ‖ Ridx β)` that vanishes on `(e_p^*)^{\otimes k}` on both
halves, is mode-symmetric on `oneVar p s j` on both halves, and is nonzero on some `oneVar p s j`
on both halves satisfies `HasTensorRank T R → m + 2 ≤ R`. -/
theorem even_flattening_plus_two {k n m R : Nat} (hk : 2 ≤ k) (p : Fin n)
    (T : Tensor F (k + k) n)
    (Lidx Ridx : Fin m → Fin k → Fin n)
    (hMinj : ∀ x : Fin m → F,
      (∀ α : Fin m, finSum m (fun β => T (appendFin (Lidx α) (Ridx β)) * x β) = 0) →
      ∀ β : Fin m, x β = 0)
    (hL0 : ∀ β : Fin k → Fin n, T (appendFin (fun _ => p) β) = 0)
    (hR0 : ∀ α : Fin k → Fin n, T (appendFin α (fun _ => p)) = 0)
    (hLsym : ∀ (s1 s2 : Fin k) (j : Fin n) (β : Fin k → Fin n),
      T (appendFin (oneVar p s1 j) β) = T (appendFin (oneVar p s2 j) β))
    (hRsym : ∀ (α : Fin k → Fin n) (s1 s2 : Fin k) (j : Fin n),
      T (appendFin α (oneVar p s1 j)) = T (appendFin α (oneVar p s2 j)))
    (hLnz : ∃ (s : Fin k) (j : Fin n) (β : Fin k → Fin n), T (appendFin (oneVar p s j) β) ≠ 0)
    (hRnz : ∃ (α : Fin k → Fin n) (s : Fin k) (j : Fin n), T (appendFin α (oneVar p s j)) ≠ 0)
    (hRank : HasTensorRank T R) :
    m + 2 ≤ R := by
  obtain ⟨v, hT⟩ := hRank
  let Lv : Fin R → Fin k → Fin n → F := fun r s =>
    v r ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right k k)⟩
  let Rv : Fin R → Fin k → Fin n → F := fun r s =>
    v r ⟨k + s.val, Nat.add_lt_add_left s.isLt k⟩
  let L : Fin R → (Fin k → Fin n) → F := fun r α => pureTensor (Lv r) α
  let Rfn : Fin R → (Fin k → Fin n) → F := fun r β => pureTensor (Rv r) β
  have hT_split : ∀ (α β : Fin k → Fin n),
      T (appendFin α β) = finSum R (fun r => L r α * Rfn r β) := by
    intro α β
    rw [hT (appendFin α β)]
    apply finSum_congr; intro r
    exact pureTensor_appendFin (v r) α β
  apply Classical.byContradiction
  intro hlt
  have hRle : R ≤ m + 1 := by omega
  -- Case split: are the right tensors `Rfn 0, ..., Rfn (R-1)` linearly independent?
  by_cases hRind : ∀ c : Fin R → F, (∀ β : Fin k → Fin n, finSum R (fun r => c r * Rfn r β) = 0) → ∀ r, c r = 0
  · -- Case 1: `Rfn` linearly independent ⇒ every left annihilator of `T` kills every `L r`!
    have hL_zero : ∀ r : Fin R, L r (fun _ => p) = 0 :=
      hRind (fun r => L r (fun _ => p)) (fun β => by rw [← hT_split (fun _ => p) β, hL0 β])
    have hL_sym : ∀ (s1 s2 : Fin k) (j : Fin n) (r : Fin R),
        L r (oneVar p s1 j) = L r (oneVar p s2 j) := by
      intro s1 s2 j
      have hdiff : ∀ r : Fin R, L r (oneVar p s1 j) - L r (oneVar p s2 j) = 0 :=
        hRind (fun r => L r (oneVar p s1 j) - L r (oneVar p s2 j)) (fun β => by
          have hs : finSum R (fun r => (L r (oneVar p s1 j) - L r (oneVar p s2 j)) * Rfn r β) =
                    finSum R (fun r => L r (oneVar p s1 j) * Rfn r β) -
                    finSum R (fun r => L r (oneVar p s2 j) * Rfn r β) := by
            rw [← finSum_sub]; apply finSum_congr; intro r; rw [Field.sub_mul]
          rw [hs, ← hT_split, ← hT_split, hLsym s1 s2 j β, Field.sub_self])
      intro r; exact Field.eq_of_sub_eq_zero (hdiff r)
    obtain ⟨s, j, β, hnz⟩ := hLnz
    apply hnz
    rw [hT_split]
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro r
    have h0r := rank1_oneVar_zero_of_ann hk p (Lv r) (hL_zero r) (fun s1 s2 j' => hL_sym s1 s2 j' r) s j
    change L r (oneVar p s j) * Rfn r β = 0
    dsimp only [L]
    rw [h0r, Field.zero_mul]
  · -- Case 2: `Rfn` linearly dependent! Eliminate one redundant `r0`!
    have hex_dep : ∃ c : Fin R → F,
        (∀ β : Fin k → Fin n, finSum R (fun r => c r * Rfn r β) = 0) ∧ ∃ r0 : Fin R, c r0 ≠ 0 := by
      apply Classical.byContradiction; intro hnone
      apply hRind; intro c hc r
      exact Classical.byContradiction (fun hcr => hnone ⟨c, hc, ⟨r, hcr⟩⟩)
    obtain ⟨c, hc_zero, r0, hr0⟩ := hex_dep
    cases R with
    | zero => exact Fin.elim0 r0
    | succ R' =>
      -- `Rfn r0 β = ∑_{t : Fin R'} d t * Rfn (removeIdx r0 t) β` where `d t = -(inv (c r0) * c (removeIdx r0 t))`!
      let d : Fin R' → F := fun t => -(Field.inv (c r0) * c (removeIdx r0 t))
      have hRfn_r0 : ∀ β : Fin k → Fin n,
          Rfn r0 β = finSum R' (fun t => d t * Rfn (removeIdx r0 t) β) := by
        intro β
        have hz := hc_zero β
        rw [finSum_split_idx r0] at hz
        have h1 : c r0 * Rfn r0 β = -(finSum R' (fun t => c (removeIdx r0 t) * Rfn (removeIdx r0 t) β)) :=
          (Field.neg_unique (by rw [Field.add_comm]; exact hz))
        have h2 := congrArg (fun z => Field.inv (c r0) * z) h1
        rw [← Field.mul_assoc, Field.inv_mul_cancel hr0, Field.one_mul, Field.mul_neg] at h2
        rw [h2, ← finSum_mul_left, ← finSum_neg]
        apply finSum_congr; intro t
        dsimp only [d]; rw [Field.neg_mul, Field.mul_assoc]
      -- Substitute `Rfn r0` into `T`: `T (α ‖ β) = ∑_{t : Fin R'} Ltilde t α * Rfn (removeIdx r0 t) β`!
      let Ltilde : Fin R' → (Fin k → Fin n) → F := fun t α =>
        L (removeIdx r0 t) α + d t * L r0 α
      have hT_red : ∀ (α β : Fin k → Fin n),
          T (appendFin α β) = finSum R' (fun t => Ltilde t α * Rfn (removeIdx r0 t) β) := by
        intro α β
        rw [hT_split, finSum_split_idx r0, hRfn_r0 β]
        have hmul : L r0 α * finSum R' (fun t => d t * Rfn (removeIdx r0 t) β) =
                    finSum R' (fun t => (d t * L r0 α) * Rfn (removeIdx r0 t) β) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro t; ac_rfl
        rw [hmul, Field.add_comm, ← finSum_add]
        apply finSum_congr; intro t; dsimp only [Ltilde]; rw [Field.right_distrib]
      -- Factor the injective `m × m` matrix `M` through `Fin R'` ⇒ `m ≤ R'`, hence `R' = m`!
      let M : Fin m → Fin m → F := fun α β => T (appendFin (Lidx α) (Ridx β))
      have hm_le_R' : m ≤ R' :=
        mat_factor_rank_lb M (fun α t => Ltilde t (Lidx α)) (fun t β => Rfn (removeIdx r0 t) (Ridx β))
          (fun α β => hT_red (Lidx α) (Ridx β)) hMinj
      have hR'eq : R' = m := by omega
      subst R'
      -- Now `Lmat α t := Ltilde t (Lidx α)` is an `m × m` matrix with `M = Lmat * Rmat` injective ⇒ `Lmatᵀ` is injective!
      let LmatT : Fin m → Fin m → F := fun t α => Ltilde t (Lidx α)
      have hLmatT_inj : ∀ x : Fin m → F,
          (∀ t : Fin m, finSum m (fun α => LmatT t α * x α) = 0) → ∀ α, x α = 0 := by
        intro x hx α0
        -- Show `∑_α x α * M α β = 0` for all `β`!
        have hxM : ∀ β : Fin m, finSum m (fun α => x α * M α β) = 0 := by
          intro β
          have h1 : finSum m (fun α => x α * M α β) =
                    finSum m (fun α => finSum m (fun t => (LmatT t α * x α) * Rfn (removeIdx r0 t) (Ridx β))) := by
            apply finSum_congr; intro α
            dsimp only [M, LmatT]; rw [hT_red (Lidx α) (Ridx β), ← finSum_mul_left]
            apply finSum_congr; intro t; ac_rfl
          rw [h1, finSum_swap]
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro t; rw [finSum_mul_right, hx t, Field.zero_mul]
        -- Since `M` is injective, `M` is surjective (`square_mat_surj_of_inj`), pick `y` with `M y = e_{α0}`!
        obtain ⟨y, hy⟩ := square_mat_surj_of_inj M hMinj (fun α => if α = α0 then 1 else 0)
        have hdot : finSum m (fun α => x α * (if α = α0 then (1 : F) else 0)) = 0 := by
          have h1 : ∀ α, x α * (if α = α0 then (1 : F) else 0) = x α * finSum m (fun β => M α β * y β) :=
            fun α => by rw [hy α]
          rw [finSum_congr h1]
          have h2 : finSum m (fun α => x α * finSum m (fun β => M α β * y β)) =
                    finSum m (fun α => finSum m (fun β => (x α * M α β) * y β)) := by
            apply finSum_congr; intro α; rw [← finSum_mul_left]
            apply finSum_congr; intro β; rw [Field.mul_assoc]
          rw [h2, finSum_swap]
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro β; rw [finSum_mul_right, hxM β, Field.zero_mul]
        have hval : finSum m (fun α => x α * (if α = α0 then (1 : F) else 0)) = x α0 := by
          have hp : ∀ α : Fin m, x α * (if α = α0 then (1 : F) else 0) = if α = α0 then x α else 0 := by
            intro α; by_cases h : α = α0 <;> simp [h, Field.mul_one, Field.mul_zero]
          rw [finSum_congr hp, finSum_ite_eq m α0 x]
        rw [hval] at hdot; exact hdot
      -- By `square_mat_surj_of_inj LmatT`, every `Rfn (removeIdx r0 t)` is an explicit linear combination of `{T (Lidx α ‖ ·)}`!
      have hRfn_rem_span : ∀ t : Fin m, ∃ u : Fin m → F,
          ∀ β : Fin k → Fin n, Rfn (removeIdx r0 t) β = finSum m (fun α => u α * T (appendFin (Lidx α) β)) := by
        intro t
        obtain ⟨u, hu⟩ := square_mat_surj_of_inj LmatT hLmatT_inj (fun t' => if t' = t then 1 else 0)
        refine ⟨u, fun β => ?_⟩
        have h1 : finSum m (fun α => u α * T (appendFin (Lidx α) β)) =
                  finSum m (fun α => finSum m (fun t' => (LmatT t' α * u α) * Rfn (removeIdx r0 t') β)) := by
          apply finSum_congr; intro α; rw [hT_red (Lidx α) β, ← finSum_mul_left]
          apply finSum_congr; intro t'; dsimp only [LmatT]; ac_rfl
        rw [h1, finSum_swap]
        have h2 : ∀ t' : Fin m,
            finSum m (fun α => (LmatT t' α * u α) * Rfn (removeIdx r0 t') β) =
            if t' = t then Rfn (removeIdx r0 t') β else 0 := by
          intro t'
          rw [finSum_mul_right, hu t']
          by_cases h : t' = t <;> simp [h, Field.one_mul, Field.zero_mul]
        rw [finSum_congr h2, finSum_ite_eq m t (fun t' => Rfn (removeIdx r0 t') β)]
      -- Consequently EVERY `Rfn r` (`r : Fin (m + 1)`) vanishes on `const p` and is symmetric on `oneVar p s j`!
      have hR_zero_rem : ∀ t : Fin m, Rfn (removeIdx r0 t) (fun _ => p) = 0 := by
        intro t
        obtain ⟨u, hu⟩ := hRfn_rem_span t
        rw [hu (fun _ => p)]
        rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
        intro α; rw [hR0 (Lidx α), Field.mul_zero]
      have hR_sym_rem : ∀ (t : Fin m) (s1 s2 : Fin k) (j : Fin n),
          Rfn (removeIdx r0 t) (oneVar p s1 j) = Rfn (removeIdx r0 t) (oneVar p s2 j) := by
        intro t s1 s2 j
        obtain ⟨u, hu⟩ := hRfn_rem_span t
        rw [hu (oneVar p s1 j), hu (oneVar p s2 j)]
        apply finSum_congr; intro α; rw [hRsym (Lidx α) s1 s2 j]
      have hR_zero : ∀ r : Fin (m + 1), Rfn r (fun _ => p) = 0 := by
        intro r
        by_cases hr : r = r0
        · subst hr; rw [hRfn_r0]
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro t; rw [hR_zero_rem t, Field.mul_zero]
        · -- `r = removeIdx r0 t` for some `t`
          by_cases hlt : r.val < r0.val
          · let t : Fin m := ⟨r.val, by have := r0.isLt; omega⟩
            have ht : removeIdx r0 t = r := Fin.ext (by unfold removeIdx; simp [t, hlt])
            rw [← ht]; exact hR_zero_rem t
          · let t : Fin m := ⟨r.val - 1, by
              have := r.isLt; have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); omega⟩
            have hnot : ¬ (t.val < r0.val) := by
              have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); dsimp [t]; omega
            have ht : removeIdx r0 t = r := Fin.ext (by
              have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); unfold removeIdx; simp [t, hnot]; omega)
            rw [← ht]; exact hR_zero_rem t
      have hR_sym : ∀ (r : Fin (m + 1)) (s1 s2 : Fin k) (j : Fin n),
          Rfn r (oneVar p s1 j) = Rfn r (oneVar p s2 j) := by
        intro r s1 s2 j
        by_cases hr : r = r0
        · subst hr; rw [hRfn_r0, hRfn_r0]
          apply finSum_congr; intro t; rw [hR_sym_rem t s1 s2 j]
        · by_cases hlt : r.val < r0.val
          · let t : Fin m := ⟨r.val, by have := r0.isLt; omega⟩
            have ht : removeIdx r0 t = r := Fin.ext (by unfold removeIdx; simp [t, hlt])
            rw [← ht]; exact hR_sym_rem t s1 s2 j
          · let t : Fin m := ⟨r.val - 1, by
              have := r.isLt; have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); omega⟩
            have hnot : ¬ (t.val < r0.val) := by
              have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); dsimp [t]; omega
            have ht : removeIdx r0 t = r := Fin.ext (by
              have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h); unfold removeIdx; simp [t, hnot]; omega)
            rw [← ht]; exact hR_sym_rem t s1 s2 j
      -- Contradict `hRnz` via the 4-line micro-lemma `rank1_oneVar_zero_of_ann`!
      obtain ⟨α, s, j, hnz⟩ := hRnz
      apply hnz
      rw [hT_split]
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro r
      have h0r := rank1_oneVar_zero_of_ann hk p (Rv r) (hR_zero r) (hR_sym r) s j
      change L r α * Rfn r (oneVar p s j) = 0
      dsimp only [Rfn]
      rw [h0r, Field.mul_zero]

/-- Helper: Any `m × m` matrix whose entries equal `1` iff `α.val + β.val = m - 1` (anti-diagonal) is injective! -/
theorem antidiag_mat_inj {m : Nat} (M : Fin m → Fin m → F) (c : F) (hc : c ≠ 0)
    (hM : ∀ α β : Fin m, M α β = if α.val + β.val + 1 = m then c else 0) :
    ∀ x : Fin m → F, (∀ α : Fin m, finSum m (fun β => M α β * x β) = 0) → ∀ β, x β = 0 := by
  intro x hx β
  let α : Fin m := ⟨m - 1 - β.val, by have := β.isLt; omega⟩
  have hrow := hx α
  have hpt : ∀ β' : Fin m, M α β' * x β' = if β' = β then c * x β else 0 := by
    intro β'
    rw [hM α β']
    by_cases h : β' = β
    · subst h
      have hsum : α.val + β'.val + 1 = m := by dsimp [α]; have := β'.isLt; omega
      simp [hsum]
    · have hne : α.val + β'.val + 1 ≠ m := by
        intro hs; apply h; apply Fin.ext; dsimp [α] at hs; have := β.isLt; omega
      simp [h, hne, Field.zero_mul]
  rw [finSum_congr hpt, finSum_ite_eq m β (fun _ => c * x β)] at hrow
  rcases Field.mul_eq_zero hrow with h | h
  · exact absurd h hc
  · exact h

end FlatteningPlusTwo

/-! ## Four Immediate Arbitrary-Field Corollaries (`perm_4`, `D_{1,1,2}`, `D_{1,3}`, `D_{2,2,2}`) -/

section Corollaries

variable {F : Type} [Field F]

/-- Convenience builder for length-2 tuples `Fin 2 → Fin n`. -/
def pair2 {n : Nat} (a b : Fin n) : Fin 2 → Fin n :=
  fun s => if s.val = 0 then a else b

/-- Convenience builder for length-3 tuples `Fin 3 → Fin n`. -/
def triple3 {n : Nat} (a b c : Fin n) : Fin 3 → Fin n :=
  fun s => if s.val = 0 then a else if s.val = 1 then b else c

/-- Helper: `monomialTensor a (appendFin α β)` when `α, β : Fin 2 → Fin n` with `a p ≤ 1` vanishes on `const p`. -/
theorem monomialTensor_k2_const_zero_L {n : Nat} (a : Fin n → Nat) (p : Fin n) (hp : a p ≤ 1)
    (β : Fin 2 → Fin n) :
    monomialTensor (F := F) (d := 2 + 2) a (appendFin (fun _ => p) β) = 0 := by
  rw [monomialTensor_eq_zero_iff]
  intro h
  have h1 := h p
  rw [countVal_appendFin] at h1
  have h2 : countVal (fun _ : Fin 2 => p) p = 2 := by simp [countVal]
  omega

theorem monomialTensor_k2_const_zero_R {n : Nat} (a : Fin n → Nat) (p : Fin n) (hp : a p ≤ 1)
    (α : Fin 2 → Fin n) :
    monomialTensor (F := F) (d := 2 + 2) a (appendFin α (fun _ => p)) = 0 := by
  rw [monomialTensor_eq_zero_iff]
  intro h
  have h1 := h p
  rw [countVal_appendFin] at h1
  have h2 : countVal (fun _ : Fin 2 => p) p = 2 := by simp [countVal]
  omega

/-- Helper: `countVal (pair2 a b) i`. -/
theorem countVal_pair2 {n : Nat} (a b i : Fin n) :
    countVal (pair2 a b) i = (if a = i then 1 else 0) + (if b = i then 1 else 0) := by
  simp [countVal, pair2]

/-- Helper: `countVal (triple3 a b c) i`. -/
theorem countVal_triple3 {n : Nat} (a b c i : Fin n) :
    countVal (triple3 a b c) i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) + (if c = i then 1 else 0) := by
  simp [countVal, triple3]

/-- **Corollary 1 (`perm4_rank_lb`):** Over EVERY field `F` (including `GF2`, `GF3`),
`R_F(perm_4) = R_F(D_{1,1,1,1}) ≥ 8`. -/
theorem perm4_rank_lb {R : Nat}
    (h : HasTensorRank (monomialTensor (F := F) (d := 2 + 2) (fun _ : Fin 4 => 1)) R) :
    8 ≤ R := by
  let a : Fin 4 → Nat := fun _ => 1
  let e0 : Fin 4 := ⟨0, by omega⟩
  let e1 : Fin 4 := ⟨1, by omega⟩
  let e2 : Fin 4 := ⟨2, by omega⟩
  let e3 : Fin 4 := ⟨3, by omega⟩
  let B : Fin 6 → Fin 2 → Fin 4 := fun i =>
    match i.val with
    | 0 => pair2 e0 e1
    | 1 => pair2 e0 e2
    | 2 => pair2 e0 e3
    | 3 => pair2 e1 e2
    | 4 => pair2 e1 e3
    | _ => pair2 e2 e3
  apply even_flattening_plus_two (F := F) (k := 2) (m := 6) (by omega) e0
    (monomialTensor (F := F) (d := 2 + 2) a) B B
  · apply antidiag_mat_inj _ (1 : F) Field.one_ne_zero
    intro α β
    -- Check all 36 pairs `(α, β)` by `fin_cases`? We don't have Mathlib `fin_cases`, just match `α.val`, `β.val`!
    rcases α with ⟨av, ha⟩; rcases β with ⟨bv, hb⟩
    match av, bv with
    | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      rw [monomialTensor_eq_one_iff]; intro i
      simp only [B]
      rw [countVal_appendFin, countVal_pair2, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 | 3 => simp [a, e0, e1, e2, e3]
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 3 | 3, 4 | 3, 5
    | 4, 0 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h0 := hm e0; have h1 := hm e1; have h2 := hm e2; have h3 := hm e3
      simp only [B, countVal_appendFin, countVal_pair2, a, e0, e1, e2, e3] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
  · exact monomialTensor_k2_const_zero_L a e0 (by dsimp [a]; omega)
  · exact monomialTensor_k2_const_zero_R a e0 (by dsimp [a]; omega)
  · exact monomialTensor_appendFin_oneVar_sym_L a e0
  · exact fun α => monomialTensor_appendFin_oneVar_sym_R a α e0
  · refine ⟨⟨0, by omega⟩, e1, pair2 e2 e3, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (oneVar e0 ⟨0, by omega⟩ e1) (pair2 e2 e3)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 | 3 => simp [oneVar, countVal, a, e0, e1, e2, e3]
    rw [h1]; exact Field.one_ne_zero
  · refine ⟨pair2 e2 e3, ⟨0, by omega⟩, e1, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (pair2 e2 e3) (oneVar e0 ⟨0, by omega⟩ e1)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 | 3 => simp [oneVar, countVal, a, e0, e1, e2, e3]
    rw [h1]; exact Field.one_ne_zero
  · exact h

/-- **Corollary 2 (`monomial_112_rank_lb`):** Over EVERY field `F`, `R_F(D_{1,1,2}) ≥ 6`. -/
theorem monomial_112_rank_lb {R : Nat}
    (h : HasTensorRank (monomialTensor (F := F) (d := 2 + 2)
      (fun i : Fin 3 => if i.val = 2 then 2 else 1)) R) :
    6 ≤ R := by
  let a : Fin 3 → Nat := fun i => if i.val = 2 then 2 else 1
  let e0 : Fin 3 := ⟨0, by omega⟩
  let e1 : Fin 3 := ⟨1, by omega⟩
  let e2 : Fin 3 := ⟨2, by omega⟩
  let B : Fin 4 → Fin 2 → Fin 3 := fun i =>
    match i.val with
    | 0 => pair2 e0 e1
    | 1 => pair2 e0 e2
    | 2 => pair2 e1 e2
    | _ => pair2 e2 e2
  apply even_flattening_plus_two (F := F) (k := 2) (m := 4) (by omega) e0
    (monomialTensor (F := F) (d := 2 + 2) a) B B
  · apply antidiag_mat_inj _ (1 : F) Field.one_ne_zero
    intro α β
    rcases α with ⟨av, ha⟩; rcases β with ⟨bv, hb⟩
    match av, bv with
    | 0, 3 | 1, 2 | 2, 1 | 3, 0 =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      rw [monomialTensor_eq_one_iff]; intro i
      simp only [B]
      rw [countVal_appendFin, countVal_pair2, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [a, e0, e1, e2]
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 =>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h0 := hm e0; have h1 := hm e1; have h2 := hm e2
      simp [B, countVal_appendFin, countVal_pair2, a, e0, e1, e2] at h0 h1 h2
  · exact monomialTensor_k2_const_zero_L a e0 (by simp [a, e0])
  · exact monomialTensor_k2_const_zero_R a e0 (by simp [a, e0])
  · exact monomialTensor_appendFin_oneVar_sym_L a e0
  · exact fun α => monomialTensor_appendFin_oneVar_sym_R a α e0
  · refine ⟨⟨0, by omega⟩, e1, pair2 e2 e2, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (oneVar e0 ⟨0, by omega⟩ e1) (pair2 e2 e2)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [oneVar, countVal, a, e0, e1, e2]
    rw [h1]; exact Field.one_ne_zero
  · refine ⟨pair2 e2 e2, ⟨0, by omega⟩, e1, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (pair2 e2 e2) (oneVar e0 ⟨0, by omega⟩ e1)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [oneVar, countVal, a, e0, e1, e2]
    rw [h1]; exact Field.one_ne_zero
  · exact h

/-- **Corollary 3 (`monomial_13_rank_lb`):** Over EVERY field `F`, `R_F(D_{1,3}) ≥ 4`. -/
theorem monomial_13_rank_lb {R : Nat}
    (h : HasTensorRank (monomialTensor (F := F) (d := 2 + 2)
      (fun i : Fin 2 => if i.val = 0 then 1 else 3)) R) :
    4 ≤ R := by
  let a : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 3
  let e0 : Fin 2 := ⟨0, by omega⟩
  let e1 : Fin 2 := ⟨1, by omega⟩
  let B : Fin 2 → Fin 2 → Fin 2 := fun i =>
    if i.val = 0 then pair2 e0 e1 else pair2 e1 e1
  apply even_flattening_plus_two (F := F) (k := 2) (m := 2) (by omega) e0
    (monomialTensor (F := F) (d := 2 + 2) a) B B
  · apply antidiag_mat_inj _ (1 : F) Field.one_ne_zero
    intro α β
    rcases α with ⟨av, ha⟩; rcases β with ⟨bv, hb⟩
    match av, bv with
    | 0, 1 | 1, 0 =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      rw [monomialTensor_eq_one_iff]; intro i
      simp only [B, ↓reduceIte, show (1 : Nat) ≠ 0 by omega]
      rw [countVal_appendFin, countVal_pair2, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 => simp [a, e0, e1]
    | 0, 0 | 1, 1 =>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h0 := hm e0
      simp [B, countVal_appendFin, countVal_pair2, a, e0, e1] at h0
  · exact monomialTensor_k2_const_zero_L a e0 (by simp [a, e0])
  · exact monomialTensor_k2_const_zero_R a e0 (by simp [a, e0])
  · exact monomialTensor_appendFin_oneVar_sym_L a e0
  · exact fun α => monomialTensor_appendFin_oneVar_sym_R a α e0
  · refine ⟨⟨0, by omega⟩, e1, pair2 e1 e1, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (oneVar e0 ⟨0, by omega⟩ e1) (pair2 e1 e1)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 => simp [oneVar, countVal, a, e0, e1]
    rw [h1]; exact Field.one_ne_zero
  · refine ⟨pair2 e1 e1, ⟨0, by omega⟩, e1, ?_⟩
    have h1 : monomialTensor (F := F) (d := 2 + 2) a (appendFin (pair2 e1 e1) (oneVar e0 ⟨0, by omega⟩ e1)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_pair2]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 => simp [oneVar, countVal, a, e0, e1]
    rw [h1]; exact Field.one_ne_zero
  · exact h

/-- **Corollary 4 (`monomial_222_rank_lb`):** Over EVERY field `F` (including `GF2`, `GF3`),
`R_F(D_{2,2,2}) ≥ 9` (`k = 3`, `7 × 7` anti-diagonal submatrix + `2` = `9`, matching Waring rank `9`!). -/
theorem monomial_222_rank_lb {R : Nat}
    (h : HasTensorRank (monomialTensor (F := F) (d := 3 + 3) (fun _ : Fin 3 => 2)) R) :
    9 ≤ R := by
  let a : Fin 3 → Nat := fun _ => 2
  let e0 : Fin 3 := ⟨0, by omega⟩
  let e1 : Fin 3 := ⟨1, by omega⟩
  let e2 : Fin 3 := ⟨2, by omega⟩
  -- 7 degree-3 monomials `≤ (2, 2, 2)` ordered symmetrically so `B i + B (6 - i) = (2, 2, 2)`!
  let B : Fin 7 → Fin 3 → Fin 3 := fun i =>
    match i.val with
    | 0 => triple3 e0 e0 e1
    | 1 => triple3 e0 e0 e2
    | 2 => triple3 e0 e1 e1
    | 3 => triple3 e0 e1 e2
    | 4 => triple3 e0 e2 e2
    | 5 => triple3 e1 e1 e2
    | _ => triple3 e1 e2 e2
  apply even_flattening_plus_two (F := F) (k := 3) (m := 7) (by omega) e0
    (monomialTensor (F := F) (d := 3 + 3) a) B B
  · apply antidiag_mat_inj _ (1 : F) Field.one_ne_zero
    intro α β
    rcases α with ⟨av, ha⟩; rcases β with ⟨bv, hb⟩
    match av, bv with
    | 0, 6 | 1, 5 | 2, 4 | 3, 3 | 4, 2 | 5, 1 | 6, 0 =>
      simp only [Nat.reduceAdd, ↓reduceIte]
      rw [monomialTensor_eq_one_iff]; intro i
      simp only [B, countVal_appendFin, countVal_triple3]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [a, e0, e1, e2]
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 3 | 4, 4 | 4, 5 | 4, 6
    | 5, 0 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
    | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 =>
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]; intro hm
      have h0 := hm e0; have h1 := hm e1; have h2 := hm e2
      simp only [B, countVal_appendFin, countVal_triple3, a, e0, e1, e2] at h0 h1 h2
      simp at h0 h1 h2
  · intro β
    rw [monomialTensor_eq_zero_iff]; intro hm
    have h0 := hm e0; rw [countVal_appendFin] at h0
    have hc : countVal (fun _ : Fin 3 => e0) e0 = 3 := by simp [countVal]
    dsimp [a] at h0; omega
  · intro α
    rw [monomialTensor_eq_zero_iff]; intro hm
    have h0 := hm e0; rw [countVal_appendFin] at h0
    have hc : countVal (fun _ : Fin 3 => e0) e0 = 3 := by simp [countVal]
    dsimp [a] at h0; omega
  · exact monomialTensor_appendFin_oneVar_sym_L a e0
  · exact fun α => monomialTensor_appendFin_oneVar_sym_R a α e0
  · refine ⟨⟨0, by omega⟩, e1, triple3 e1 e2 e2, ?_⟩
    have h1 : monomialTensor (F := F) (d := 3 + 3) a (appendFin (oneVar e0 ⟨0, by omega⟩ e1) (triple3 e1 e2 e2)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_triple3]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [oneVar, countVal, a, e0, e1, e2]
    rw [h1]; exact Field.one_ne_zero
  · refine ⟨triple3 e1 e2 e2, ⟨0, by omega⟩, e1, ?_⟩
    have h1 : monomialTensor (F := F) (d := 3 + 3) a (appendFin (triple3 e1 e2 e2) (oneVar e0 ⟨0, by omega⟩ e1)) = 1 := by
      rw [monomialTensor_eq_one_iff]; intro i
      rw [countVal_appendFin, countVal_triple3]
      rcases i with ⟨iv, hi⟩
      match iv with | 0 | 1 | 2 => simp [oneVar, countVal, a, e0, e1, e2]
    rw [h1]; exact Field.one_ne_zero
  · exact h

end Corollaries

end MonomialRank
