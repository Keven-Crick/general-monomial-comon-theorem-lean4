import MonomialRank.Field

/-!
# Order-d Tensors, Monomial Polarizations, Mode Contractions & Linear-Algebra Primitives

Pure-`Init` Lean `4.37.0` foundation for `MonomialRank`:
- `finProd` over `Fin d` and `finProdNat` over `Nat`
- Elementary finite counting `finCount` on `Fin R`
- Basis & dual-basis extraction (`exists_basis_and_dual`) and matrix factorization rank LB (`mat_factor_rank_lb`)
- General order-`d` tensors `Tensor F d n := (Fin d → Fin n) → F`, `pureTensor`, `symPower`,
  `HasTensorRank`, `HasSymRank`, `monomialTensor`
- Mode-0 contraction (`contract0`), Mode-(0,1) bilinear contraction (`contract01`),
  substitution/elimination lemmas (`contract0_rank_elim`, `contract01_rank_elim`),
  and universal characteristic-free `a₀ → 1` reduction (`monomial_rank_ge_reduce_first`).
-/

namespace MonomialRank

section FinProd

variable {F : Type _} [Field F]

def finProd : (n : Nat) → (Fin n → F) → F
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

def finProdNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => finProdNat n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

theorem finProd_zero (f : Fin 0 → F) : finProd 0 f = 1 := rfl

theorem finProd_succ (n : Nat) (f : Fin (n + 1) → F) :
    finProd (n + 1) f = finProd n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finProd_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finProd_const_one (n : Nat) : finProd n (fun _ : Fin n => (1 : F)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProd, ih, Field.mul_one]

theorem finProd_mul (n : Nat) (f g : Fin n → F) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => simp only [finProd, Field.mul_one]
  | succ n ih =>
    simp only [finProd, ih]
    ac_rfl

theorem finProd_succ_first (n : Nat) (f : Fin (n + 1) → F) :
    finProd (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ * finProd n (fun i => f i.succ) := by
  induction n with
  | zero =>
    simp only [finProd, Field.one_mul, Field.mul_one]
  | succ n ih =>
    rw [finProd_succ (n + 1) f, ih (fun i => f i.castSucc), Field.mul_assoc]
    rfl

theorem finProd_eq_zero_of_exists {n : Nat} {f : Fin n → F} {j : Fin n} (hj : f j = 0) :
    finProd n f = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finProd]
    by_cases hlt : j.val < n
    · have hj' : f (⟨j.val, hlt⟩ : Fin n).castSucc = 0 := by
        have heq : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [heq]; exact hj
      rw [ih hj', Field.zero_mul]
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [heq, hj, Field.mul_zero]

theorem finProd_ne_zero {n : Nat} {f : Fin n → F} (hf : ∀ i, f i ≠ 0) :
    finProd n f ≠ 0 := by
  induction n with
  | zero => exact Field.one_ne_zero
  | succ n ih =>
    simp only [finProd]
    exact Field.mul_ne_zero (ih (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

theorem finProd_eq_zero_iff {n : Nat} {f : Fin n → F} :
    finProd n f = 0 ↔ ∃ j : Fin n, f j = 0 := by
  constructor
  · intro hz
    apply Classical.byContradiction
    intro hne
    have hall : ∀ i : Fin n, f i ≠ 0 := fun i hi => hne ⟨i, hi⟩
    exact finProd_ne_zero hall hz
  · rintro ⟨j, hj⟩
    exact finProd_eq_zero_of_exists hj

theorem finProd_split_idx {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → F) :
    finProd (n + 1) f = f p * finProd n (fun i => f (removeIdx p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp
    simp only [finProd, Field.one_mul, Field.mul_one]
  | succ n ih =>
    by_cases hlast : p.val = n + 1
    · have hp : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hp
      rw [finProd_succ, Field.mul_comm]
      congr 1
      apply finProd_congr
      intro i
      unfold removeIdx
      simp [i.isLt]; rfl
    · have hlt : p.val < n + 1 := by have := p.isLt; omega
      let p' : Fin (n + 1) := ⟨p.val, hlt⟩
      have hcast : p'.castSucc = p := Fin.ext rfl
      rw [finProd_succ, ih p' (fun i => f i.castSucc), hcast, Field.mul_assoc]
      congr 1
      rw [finProd_succ]
      have hrem_last : removeIdx p ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext; unfold removeIdx
        have hnot : ¬ (n < p.val) := by omega
        -- Wait: what if n < p.val? Since p.val < n + 1, p.val <= n, so ¬ (n < p.val)!
        simp [hnot]
      rw [hrem_last]
      congr 1
      apply finProd_congr
      intro i
      apply congrArg f
      apply Fin.ext
      unfold removeIdx
      by_cases hi : i.val < p.val
      · have hi' : i.val < p'.val := hi
        simp [hi, hi']
      · have hi' : ¬ (i.val < p'.val) := hi
        simp [hi, hi']

theorem finProd_ite_one {n : Nat} (j : Fin n) (c : F) :
    finProd n (fun i => if i = j then c else 1) = c := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [finProd_split_idx j]
    simp only [↓reduceIte]
    have hz : ∀ i : Fin n, (if removeIdx j i = j then c else (1 : F)) = 1 := by
      intro i; simp [removeIdx_ne j i]
    rw [finProd_congr hz, finProd_const_one, Field.mul_one]

theorem finProd_add_split (m n : Nat) (f : Fin (m + n) → F) :
    finProd (m + n) f =
      finProd m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) *
      finProd n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    simp only [finProd, Field.mul_one]
    apply finProd_congr; intro i; rfl
  | succ n ih =>
    have h1 : finProd (m + (n + 1)) f =
              finProd (m + n) (fun k => f k.castSucc) * f ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
    rw [h1, ih (fun k => f k.castSucc), Field.mul_assoc]
    rfl

theorem removeIdx_val {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    (removeIdx p i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold removeIdx; split <;> rfl

theorem removeIdx_inj {n : Nat} (p : Fin (n + 1)) {a b : Fin n} (h : removeIdx p a = removeIdx p b) :
    a = b := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [removeIdx_val, removeIdx_val] at hv
  split at hv <;> split at hv <;> omega

theorem finProd_swapIdx {n : Nat} (p q : Fin n) (f : Fin n → F) :
    finProd n (fun i => f (swapIdx p q i)) = finProd n f := by
  by_cases hpq : p = q
  · subst hpq
    apply finProd_congr; intro i
    unfold swapIdx; by_cases h : i = p <;> simp [h]
  · cases n with
    | zero => exact Fin.elim0 p
    | succ n =>
      rw [finProd_split_idx p (fun i => f (swapIdx p q i)), finProd_split_idx q f]
      have hsp : swapIdx p q p = q := by unfold swapIdx; simp
      rw [hsp]
      congr 1
      -- Need `q` in the image of `removeIdx p` and `p` in the image of `removeIdx q`!
      -- Even simpler: compare by splitting `removeIdx p` at preimage of `q`, OR prove `finProd_bij`!
      cases n with
      | zero =>
        exfalso; exact hpq (Fin.ext (by have := p.isLt; have := q.isLt; omega))
      | succ n' =>
        -- Find `q0 : Fin (n' + 1)` with `removeIdx p q0 = q` and `p0 : Fin (n' + 1)` with `removeIdx q p0 = p`
        let q0 : Fin (n' + 1) :=
          if h : q.val < p.val then ⟨q.val, by have := p.isLt; omega⟩
          else ⟨q.val - 1, by have := q.isLt; have hne : q.val ≠ p.val := fun he => hpq (Fin.ext he.symm); omega⟩
        let p0 : Fin (n' + 1) :=
          if h : p.val < q.val then ⟨p.val, by have := q.isLt; omega⟩
          else ⟨p.val - 1, by have := p.isLt; have hne : p.val ≠ q.val := fun he => hpq (Fin.ext he); omega⟩
        have hq0 : removeIdx p q0 = q := by
          apply Fin.ext; unfold removeIdx q0
          by_cases h : q.val < p.val
          · simp [h]
          · have hne : q.val ≠ p.val := fun he => hpq (Fin.ext he.symm)
            have hnot : ¬ (q.val - 1 < p.val) := by omega
            simp [h, hnot]; omega
        have hp0 : removeIdx q p0 = p := by
          apply Fin.ext; unfold removeIdx p0
          by_cases h : p.val < q.val
          · simp [h]
          · have hne : p.val ≠ q.val := fun he => hpq (Fin.ext he)
            have hnot : ¬ (p.val - 1 < q.val) := by omega
            simp [h, hnot]; omega
        rw [finProd_split_idx q0, finProd_split_idx p0, hq0, hp0]
        have hsq : swapIdx p q q = p := by unfold swapIdx; simp [Ne.symm hpq]
        rw [hsq]
        congr 1
        -- Now both sides omit both `p` and `q` in increasing order!
        apply finProd_congr
        intro i
        have hne1 : removeIdx p (removeIdx q0 i) ≠ p := removeIdx_ne p _
        have hne2 : removeIdx p (removeIdx q0 i) ≠ q := by
          intro heq
          rw [← hq0] at heq
          exact removeIdx_ne q0 i (removeIdx_inj p heq)
        have hswap_id : swapIdx p q (removeIdx p (removeIdx q0 i)) = removeIdx p (removeIdx q0 i) := by
          unfold swapIdx; simp [hne1, hne2]
        rw [hswap_id]
        apply congrArg f
        apply Fin.ext
        -- Check `val` of removing two distinct indices `p, q` in either order is identical!
        have hval : (removeIdx p (removeIdx q0 i)).val = (removeIdx q (removeIdx p0 i)).val := by
          rw [removeIdx_val, removeIdx_val, removeIdx_val, removeIdx_val]
          have hq0v : q0.val = if q.val < p.val then q.val else q.val - 1 := by
            dsimp only [q0]; split <;> rfl
          have hp0v : p0.val = if p.val < q.val then p.val else p.val - 1 := by
            dsimp only [p0]; split <;> rfl
          rw [hq0v, hp0v]
          have hne : p.val ≠ q.val := fun he => hpq (Fin.ext he)
          by_cases hlt : p.val < q.val
          · have hnot : ¬ (q.val < p.val) := by omega
            simp only [hlt, hnot, ↓reduceIte]
            by_cases ha : i.val < p.val
            · have hb : i.val < q.val - 1 := by omega
              have hc : i.val < q.val := by omega
              simp only [ha, hb, hc, ↓reduceIte]
            · by_cases hb : i.val < q.val - 1
              · have hc : i.val + 1 < q.val := by omega
                simp only [ha, hb, hc, ↓reduceIte]
              · have hc : ¬ (i.val + 1 < p.val) := by omega
                have hd : ¬ (i.val + 1 < q.val) := by omega
                simp only [ha, hb, hc, hd, ↓reduceIte]
          · have hgt : q.val < p.val := by omega
            simp only [hlt, hgt, ↓reduceIte]
            by_cases ha : i.val < q.val
            · have hb : i.val < p.val - 1 := by omega
              have hc : i.val < p.val := by omega
              simp only [ha, hb, hc, ↓reduceIte]
            · by_cases hb : i.val < p.val - 1
              · have hc : i.val + 1 < p.val := by omega
                simp only [ha, hb, hc, ↓reduceIte]
              · have hc : ¬ (i.val + 1 < q.val) := by omega
                have hd : ¬ (i.val + 1 < p.val) := by omega
                simp only [ha, hb, hc, hd, ↓reduceIte]
        exact hval

theorem finProdNat_pos {n : Nat} {f : Fin n → Nat} (hf : ∀ i, 0 < f i) : 0 < finProdNat n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [finProdNat]
    exact Nat.mul_pos (ih (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

end FinProd

/-! ## Elementary Finite Counting on `Fin R` -/

section FinCount

def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumNat, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumNat_zero (n : Nat) : finSumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumNat, ih]

theorem finSumNat_add (n : Nat) (f g : Fin n → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumNat, ih]; omega

theorem finSumNat_ite_eq {n : Nat} (j : Fin n) (v : Fin n → Nat) :
    finSumNat n (fun i => if i = j then v i else 0) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSumNat]
    by_cases hlt : j.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hcast : ∀ i : Fin n,
          (if i.castSucc = j then v i.castSucc else 0) =
          if i = ⟨j.val, hlt⟩ then v i.castSucc else 0 := by
        intro i; by_cases hi : i = ⟨j.val, hlt⟩
        · subst hi; have : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl; simp [this]
        · have : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this)); simp [hi, this]
      rw [finSumNat_congr hcast, ih ⟨j.val, hlt⟩]; simp [hne]
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; have := j.isLt; omega)
      have hz : ∀ i : Fin n, (if i.castSucc = j then v i.castSucc else 0) = 0 := by
        intro i
        have : i.castSucc ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; have := i.isLt; omega
        simp [this]
      rw [finSumNat_congr hz, finSumNat_zero, Nat.zero_add]; simp [heq]

theorem finSumNat_succ_first (n : Nat) (f : Fin (n + 1) → Nat) :
    finSumNat (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSumNat n (fun i => f i.succ) := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    rw [finSumNat, ih (fun i => f i.castSucc), Nat.add_assoc]
    rfl

theorem finSumNat_le_of_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat n f ≤ finSumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

noncomputable def cardFin : (n : Nat) → (Fin n → Prop) → Nat
  | 0, _ => 0
  | n' + 1, P => cardFin n' (fun i => P i.castSucc) +
                 @ite Nat (P ⟨n', Nat.lt_succ_self n'⟩) (Classical.propDecidable _) 1 0

theorem cardFin_zero (P : Fin 0 → Prop) : cardFin 0 P = 0 := rfl

theorem cardFin_succ (n : Nat) (P : Fin (n + 1) → Prop) :
    cardFin (n + 1) P =
      cardFin n (fun i => P i.castSucc) +
      @ite Nat (P ⟨n, Nat.lt_succ_self n⟩) (Classical.propDecidable _) 1 0 := rfl

theorem cardFin_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    cardFin n P = cardFin n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cardFin_succ, cardFin_succ, ih (fun i => h i.castSucc)]
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
    · have hq : Q ⟨n, Nat.lt_succ_self n⟩ := (h _).mp hp
      simp [hp, hq]
    · have hq : ¬ Q ⟨n, Nat.lt_succ_self n⟩ := fun hq => hp ((h _).mpr hq)
      simp [hp, hq]

theorem cardFin_false (n : Nat) : cardFin n (fun _ => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cardFin_succ, ih]; simp

theorem cardFin_true (n : Nat) : cardFin n (fun _ => True) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cardFin_succ, ih]; simp

theorem cardFin_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    cardFin n P ≤ cardFin n Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [cardFin_succ, cardFin_succ]
    have h1 := ih (fun i => h i.castSucc)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
    · have hq := h _ hp; simp [hp, hq]; omega
    · by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩ <;> simp [hp, hq] <;> omega

theorem cardFin_le (n : Nat) (P : Fin n → Prop) : cardFin n P ≤ n := by
  have h1 : cardFin n P ≤ cardFin n (fun _ => True) := cardFin_mono (fun _ _ => trivial)
  rw [cardFin_true] at h1; exact h1

theorem cardFin_add_compl (n : Nat) (P : Fin n → Prop) :
    cardFin n P + cardFin n (fun i => ¬ P i) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cardFin_succ, cardFin_succ]
    have h1 := ih (fun i => P i.castSucc)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ <;> simp [hp] <;> omega

theorem cardFin_or_le (n : Nat) (P Q : Fin n → Prop) :
    cardFin n (fun i => P i ∨ Q i) ≤ cardFin n P + cardFin n Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [cardFin_succ, cardFin_succ, cardFin_succ]
    have h1 := ih (fun i => P i.castSucc) (fun i => Q i.castSucc)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ <;> by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩ <;>
      simp [hp, hq] <;> omega

theorem cardFin_eq_singleton {n : Nat} (j : Fin n) :
    cardFin n (fun i => i = j) = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [cardFin_succ]
    by_cases hlt : j.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hcast : ∀ i : Fin n, (i.castSucc = j) ↔ (i = ⟨j.val, hlt⟩) := by
        intro i; constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
      rw [cardFin_congr hcast, ih ⟨j.val, hlt⟩]; simp [hne]
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; have := j.isLt; omega)
      have hfalse : ∀ i : Fin n, (i.castSucc = j) ↔ False := by
        intro i; constructor
        · intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; have := i.isLt; omega
        · intro h; exact False.elim h
      rw [cardFin_congr hfalse, cardFin_false]; simp [heq]

theorem cardFin_split_idx {n : Nat} (j : Fin n) (P : Fin n → Prop) :
    cardFin n P = cardFin n (fun i => P i ∧ i ≠ j) +
      @ite Nat (P j) (Classical.propDecidable _) 1 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [cardFin_succ, cardFin_succ]
    by_cases hlt : j.val < n
    · let j' : Fin n := ⟨j.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h1 : cardFin n (fun i => P i.castSucc) =
                cardFin n (fun i => P i.castSucc ∧ i ≠ j') +
                @ite Nat (P j'.castSucc) (Classical.propDecidable _) 1 0 := ih j' (fun i => P i.castSucc)
      have hjeq : j'.castSucc = j := Fin.ext rfl
      rw [hjeq] at h1
      have hc : cardFin n (fun i => P i.castSucc ∧ i.castSucc ≠ j) =
                cardFin n (fun i => P i.castSucc ∧ i ≠ j') := by
        apply cardFin_congr; intro i; constructor
        · rintro ⟨hp, hne'⟩; exact ⟨hp, fun heq => hne' (by rw [heq, hjeq])⟩
        · rintro ⟨hp, hne'⟩; exact ⟨hp, fun heq => hne' (Fin.ext (by have := congrArg Fin.val heq; exact this))⟩
      rw [hc, h1]
      by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ <;> by_cases hpj : P j <;> simp [hp, hpj, hne] <;> omega
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; have := j.isLt; omega)
      have hc : cardFin n (fun i => P i.castSucc ∧ i.castSucc ≠ j) =
                cardFin n (fun i => P i.castSucc) := by
        apply cardFin_congr; intro i; constructor
        · exact And.left
        · intro hp; refine ⟨hp, fun h => ?_⟩
          have hv := congrArg Fin.val h; dsimp [Fin.castSucc] at hv; have := i.isLt; omega
      rw [hc, heq]
      by_cases hpj : P j <;> simp [hpj]

theorem cardFin_pos_of_exists {n : Nat} {P : Fin n → Prop} {j : Fin n} (hj : P j) :
    1 ≤ cardFin n P := by
  rw [cardFin_split_idx j P]
  simp [hj]

theorem exists_of_cardFin_pos {n : Nat} {P : Fin n → Prop} (h : 0 < cardFin n P) :
    ∃ j : Fin n, P j := by
  induction n with
  | zero => rw [cardFin_zero] at h; omega
  | succ n ih =>
    rw [cardFin_succ] at h
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hp⟩
    · simp [hp] at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j.castSucc, hj⟩

/-- Extract a surjective/bijective enumeration of `{r : Fin R // P r}` of length `cardFin R P`. -/
theorem cardFin_enum (R : Nat) (P : Fin R → Prop) :
    ∃ e : Fin (cardFin R P) → Fin R,
      (∀ k, P (e k)) ∧
      (∀ k1 k2, e k1 = e k2 → k1 = k2) ∧
      (∀ r, P r → ∃ k, e k = r) := by
  induction R with
  | zero =>
    exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun r => Fin.elim0 r⟩
  | succ R ih =>
    obtain ⟨e0, hp0, hinj0, hsurj0⟩ := ih (fun r => P r.castSucc)
    rw [cardFin_succ]
    by_cases hlast : P ⟨R, Nat.lt_succ_self R⟩
    · have hite : @ite Nat (P ⟨R, Nat.lt_succ_self R⟩) (Classical.propDecidable _) 1 0 = 1 := by
        simp [hlast]
      rw [hite]
      let m := cardFin R (fun r => P r.castSucc)
      refine ⟨fun k => if hk : k.val < m then (e0 ⟨k.val, hk⟩).castSucc else ⟨R, Nat.lt_succ_self R⟩,
              ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k.val < m
        · simp [hk]; exact hp0 ⟨k.val, hk⟩
        · simp [hk]; exact hlast
      · intro k1 k2 heq
        by_cases h1 : k1.val < m <;> by_cases h2 : k2.val < m
        · simp only [h1, h2, ↓reduceDIte] at heq
          have heq0 : e0 ⟨k1.val, h1⟩ = e0 ⟨k2.val, h2⟩ := Fin.ext (by have := congrArg Fin.val heq; exact this)
          have hk := hinj0 _ _ heq0
          exact Fin.ext (by have := congrArg Fin.val hk; exact this)
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hv := congrArg Fin.val heq; dsimp [Fin.castSucc] at hv
          have := (e0 ⟨k1.val, h1⟩).isLt; omega
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hv := congrArg Fin.val heq; dsimp [Fin.castSucc] at hv
          have := (e0 ⟨k2.val, h2⟩).isLt; omega
        · have hk1 := k1.isLt; have hk2 := k2.isLt; exact Fin.ext (by omega)
      · intro r hr
        by_cases hlt : r.val < R
        · have hr' : P (⟨r.val, hlt⟩ : Fin R).castSucc := by
            have heq : (⟨r.val, hlt⟩ : Fin R).castSucc = r := Fin.ext rfl
            rw [heq]; exact hr
          obtain ⟨k, hk⟩ := hsurj0 ⟨r.val, hlt⟩ hr'
          refine ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ?_⟩
          dsimp only
          have hklt : k.val < m := k.isLt
          simp only [hklt, ↓reduceDIte]
          rw [hk]
          exact Fin.ext rfl
        · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
          have hnot : ¬ (m < m) := Nat.lt_irrefl m
          dsimp only
          simp only [hnot, ↓reduceDIte]
          exact Fin.ext (by dsimp; have := r.isLt; omega)
    · have hite : @ite Nat (P ⟨R, Nat.lt_succ_self R⟩) (Classical.propDecidable _) 1 0 = 0 := by
        simp [hlast]
      rw [hite, Nat.add_zero]
      refine ⟨fun k => (e0 k).castSucc, fun k => hp0 k, ?_, ?_⟩
      · intro k1 k2 heq
        exact hinj0 k1 k2 (Fin.ext (by have := congrArg Fin.val heq; exact this))
      · intro r hr
        have hlt : r.val < R := by
          have hle := r.isLt
          by_cases heq : r.val = R
          · exfalso; exact hlast (by have : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) = r := Fin.ext heq.symm; rw [this]; exact hr)
          · omega
        have hr' : P (⟨r.val, hlt⟩ : Fin R).castSucc := by
          have : (⟨r.val, hlt⟩ : Fin R).castSucc = r := Fin.ext rfl
          rw [this]; exact hr
        obtain ⟨k, hk⟩ := hsurj0 ⟨r.val, hlt⟩ hr'
        exact ⟨k, by dsimp only; rw [hk]; exact Fin.ext rfl⟩

/-- Restricting a `finSum` to the subset `{r : Fin R // P r}` when `f r = 0` outside `P`. -/
theorem finSum_restrict_pred {F : Type _} [Field F] {R : Nat} (P : Fin R → Prop) (f : Fin R → F)
    (hzero : ∀ r, ¬ P r → f r = 0)
    (e : Fin (cardFin R P) → Fin R)
    (heP : ∀ k, P (e k))
    (heInj : ∀ k1 k2, e k1 = e k2 → k1 = k2)
    (heSurj : ∀ r, P r → ∃ k, e k = r) :
    finSum R f = finSum (cardFin R P) (fun k => f (e k)) := by
  have h1 : ∀ r : Fin R, f r = finSum (cardFin R P) (fun k => if e k = r then f (e k) else 0) := by
    intro r
    by_cases hr : P r
    · obtain ⟨k0, hk0⟩ := heSurj r hr
      have hm : ∀ k : Fin (cardFin R P),
          (if e k = r then f (e k) else 0) = if k = k0 then f (e k0) else 0 := by
        intro k
        by_cases hk : k = k0
        · subst hk; simp [hk0]
        · have hne : e k ≠ r := fun h => hk (heInj k k0 (by rw [h, hk0]))
          simp [hk, hne]
      rw [finSum_congr hm, finSum_ite_eq (cardFin R P) k0 (fun _ => f (e k0)), hk0]
    · rw [hzero r hr]
      have hm : ∀ k : Fin (cardFin R P), (if e k = r then f (e k) else (0 : F)) = 0 := by
        intro k
        have hne : e k ≠ r := fun h => hr (by rw [← h]; exact heP k)
        simp [hne]
      rw [finSum_congr hm, finSum_const_zero]
  rw [finSum_congr h1, finSum_swap]
  apply finSum_congr; intro k
  exact finSum_ite_eq_right R (e k) (fun _ => f (e k))

/-- If `e : Fin k → Fin R` is injective and `∀ i, P (e i)`, then `k ≤ cardFin R P`. -/
theorem le_cardFin_of_inj {R k : Nat} (P : Fin R → Prop) (e : Fin k → Fin R)
    (heP : ∀ i, P (e i)) (heInj : ∀ i j, e i = e j → i = j) :
    k ≤ cardFin R P := by
  induction k generalizing P with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let last : Fin R := e ⟨k, Nat.lt_succ_self k⟩
    rw [cardFin_split_idx last P]
    have hlast : P last := heP ⟨k, Nat.lt_succ_self k⟩
    simp only [hlast, ↓reduceIte]
    have hsub : k ≤ cardFin R (fun r => P r ∧ r ≠ last) := by
      apply ih (fun r => P r ∧ r ≠ last) (fun i => e i.castSucc)
      · intro i
        refine ⟨heP i.castSucc, fun heq => ?_⟩
        have h := heInj i.castSucc ⟨k, Nat.lt_succ_self k⟩ heq
        have hv := congrArg Fin.val h; dsimp [Fin.castSucc] at hv; have := i.isLt; omega
      · intro i j heq
        have h := heInj i.castSucc j.castSucc heq
        exact Fin.ext (by have := congrArg Fin.val h; exact this)
    omega

/-- Counting the image of an injective map `f : Fin m → F` avoiding a single forbidden value `bad`. -/
theorem exists_sub_avoiding_one {α : Type} {m : Nat} (f : Fin (m + 1) → α)
    (hinj : ∀ i j, f i = f j → i = j) (bad : α) :
    ∃ g : Fin m → Fin (m + 1),
      (∀ i j, g i = g j → i = j) ∧ (∀ i, f (g i) ≠ bad) := by
  by_cases hex : ∃ p : Fin (m + 1), f p = bad
  · obtain ⟨p, hp⟩ := hex
    refine ⟨removeIdx p, ?_, ?_⟩
    · intro i j heq
      apply Fin.ext; have hv := congrArg Fin.val heq; unfold removeIdx at hv
      split at hv <;> split at hv <;> dsimp at hv <;> omega
    · intro i hfi
      exact removeIdx_ne p i (hinj _ _ (by rw [hfi, hp]))
  · refine ⟨Fin.castSucc, ?_, ?_⟩
    · intro i j heq; exact Fin.ext (by have := congrArg Fin.val heq; exact this)
    · intro i hfi; exact hex ⟨i.castSucc, hfi⟩

theorem cardFin_bij {n : Nat} (e eInv : Fin n → Fin n)
    (h1 : ∀ i, eInv (e i) = i) (h2 : ∀ i, e (eInv i) = i) (P : Fin n → Prop) :
    cardFin n (fun i => P (e i)) = cardFin n P := by
  apply Nat.le_antisymm
  · obtain ⟨en, hp, hinj, _⟩ := cardFin_enum n (fun i => P (e i))
    exact le_cardFin_of_inj P (fun k => e (en k)) hp (fun k1 k2 h =>
      hinj k1 k2 (by have := congrArg eInv h; rw [h1, h1] at this; exact this))
  · obtain ⟨en, hp, hinj, _⟩ := cardFin_enum n P
    exact le_cardFin_of_inj (fun i => P (e i)) (fun k => eInv (en k))
      (fun k => by rw [h2]; exact hp k)
      (fun k1 k2 h => hinj k1 k2 (by have := congrArg e h; rw [h2, h2] at this; exact this))

end FinCount

/-! ## Finite-Dimensional Linear Algebra: Basis, Dual Basis, and Matrix Factorization Rank LB -/

section LinearAlgebra

variable {F : Type _} [Field F]

/-- If an `m × m` injective matrix `M` factors as `M = L * R_mat` through `F^R`, then `m ≤ R`. -/
theorem mat_factor_rank_lb {m R : Nat} (M : Fin m → Fin m → F)
    (L : Fin m → Fin R → F) (Rmat : Fin R → Fin m → F)
    (hfac : ∀ i j, M i j = finSum R (fun r => L i r * Rmat r j))
    (hinj : ∀ x : Fin m → F, (∀ i, finSum m (fun j => M i j * x j) = 0) → ∀ j, x j = 0) :
    m ≤ R := by
  apply Classical.byContradiction
  intro hlt
  have hRm : R < m := by omega
  obtain ⟨x, ⟨j0, hj0⟩, hRx⟩ := exists_nonzero_kernel_field R m hRm Rmat
  have hMx : ∀ i : Fin m, finSum m (fun j => M i j * x j) = 0 := by
    intro i
    have h1 : finSum m (fun j => M i j * x j) =
              finSum m (fun j => finSum R (fun r => L i r * (Rmat r j * x j))) := by
      apply finSum_congr; intro j
      rw [hfac i j, ← finSum_mul_right]
      apply finSum_congr; intro r; rw [Field.mul_assoc]
    rw [h1, finSum_swap]
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro r
    rw [finSum_mul_left, hRx r, Field.mul_zero]
  exact hj0 (hinj x hMx j0)

/-- If `p : Fin R → Fin m → F` spans `F^m`, then there exist `m` indices `idx : Fin m → Fin R`
and a dual basis `f : Fin m → Fin m → F` satisfying BOTH `f · p(idx) = I_m` and `p(idx) · f = I_m`! -/
theorem exists_basis_and_dual {R m : Nat} (p : Fin R → Fin m → F)
    (hspan : ∀ c : Fin m → F, (∀ r : Fin R, finSum m (fun a => c a * p r a) = 0) → ∀ a, c a = 0) :
    ∃ (idx : Fin m → Fin R) (f : Fin m → Fin m → F),
      (∀ i j : Fin m, finSum m (fun a => f i a * p (idx j) a) = if i = j then 1 else 0) ∧
      (∀ a b : Fin m, finSum m (fun i => p (idx i) a * f i b) = if a = b then 1 else 0) := by
  -- Step 1: By induction on `k ≤ m`, build `k` linearly independent vectors from `p`.
  have hstep : ∀ k : Nat, k ≤ m →
      ∃ idx : Fin k → Fin R,
        ∀ d : Fin k → F, (∀ a : Fin m, finSum k (fun i => p (idx i) a * d i) = 0) → ∀ i, d i = 0 := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
    | succ k ih =>
      intro hkm
      obtain ⟨idx0, hind0⟩ := ih (by omega)
      -- Find nonzero `c : Fin m → F` orthogonal to `p (idx0 0), ..., p (idx0 (k-1))`
      obtain ⟨c, ⟨a0, ha0⟩, hc0⟩ :=
        exists_nonzero_kernel_field k m (by omega) (fun i a => p (idx0 i) a)
      -- Since `p` spans `F^m`, there exists `r0 : Fin R` with `c · p r0 ≠ 0`
      have hex : ∃ r0 : Fin R, finSum m (fun a => c a * p r0 a) ≠ 0 := by
        apply Classical.byContradiction; intro hnone
        have hall : ∀ r : Fin R, finSum m (fun a => c a * p r a) = 0 := fun r =>
          Classical.byContradiction (fun h => hnone ⟨r, h⟩)
        exact ha0 (hspan c hall a0)
      obtain ⟨r0, hr0⟩ := hex
      let idx1 : Fin (k + 1) → Fin R := fun i =>
        if h : i.val < k then idx0 ⟨i.val, h⟩ else r0
      refine ⟨idx1, fun d hd => ?_⟩
      -- Dot `∑_i p (idx1 i) a * d i = 0` with `c a` to get `d k = 0`!
      have hdot : finSum m (fun a => c a * finSum (k + 1) (fun i => p (idx1 i) a * d i)) = 0 := by
        rw [finSum_congr (fun a => by rw [hd a, Field.mul_zero]), finSum_const_zero]
      have hswap : finSum m (fun a => c a * finSum (k + 1) (fun i => p (idx1 i) a * d i)) =
                   finSum (k + 1) (fun i => finSum m (fun a => c a * p (idx1 i) a) * d i) := by
        have h1 : finSum m (fun a => c a * finSum (k + 1) (fun i => p (idx1 i) a * d i)) =
                  finSum m (fun a => finSum (k + 1) (fun i => c a * p (idx1 i) a * d i)) := by
          apply finSum_congr; intro a; rw [← finSum_mul_left]
          apply finSum_congr; intro i; rw [Field.mul_assoc]
        rw [h1, finSum_swap]
        apply finSum_congr; intro i; rw [finSum_mul_right]
      rw [hswap, finSum_succ] at hdot
      have hpref : finSum k (fun i => finSum m (fun a => c a * p (idx1 i.castSucc) a) * d i.castSucc) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
        intro i
        have hi : idx1 i.castSucc = idx0 i := by dsimp [idx1, Fin.castSucc]; simp [i.isLt]
        rw [hi]
        have hci : finSum m (fun a => c a * p (idx0 i) a) = 0 := by
          rw [finSum_congr (fun a => Field.mul_comm (c a) (p (idx0 i) a))]
          exact hc0 i
        rw [hci, Field.zero_mul]
      have hlast : idx1 ⟨k, Nat.lt_succ_self k⟩ = r0 := by dsimp [idx1]; simp
      rw [hpref, Field.zero_add, hlast] at hdot
      have hdk : d ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        rcases Field.mul_eq_zero hdot with h | h
        · exact absurd h hr0
        · exact h
      have hd0 : ∀ i : Fin k, d i.castSucc = 0 := by
        apply hind0 (fun i => d i.castSucc)
        intro a
        have hda := hd a
        rw [finSum_succ] at hda
        have hpref2 : finSum k (fun i => p (idx1 i.castSucc) a * d i.castSucc) =
                      finSum k (fun i => p (idx0 i) a * d i.castSucc) := by
          apply finSum_congr; intro i
          have hi : idx1 i.castSucc = idx0 i := by dsimp [idx1, Fin.castSucc]; simp [i.isLt]
          rw [hi]
        rw [hpref2, hdk, Field.mul_zero, Field.add_zero] at hda
        exact hda
      intro i
      by_cases hi : i.val < k
      · have heq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [← heq]; exact hd0 ⟨i.val, hi⟩
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [heq]; exact hdk
  -- Step 2: At `k = m`, invert the square matrix `A a j := p (idx j) a` via `square_mat_surj_of_inj`!
  obtain ⟨idx, hind⟩ := hstep m (Nat.le_refl m)
  let A : Fin m → Fin m → F := fun a j => p (idx j) a
  have hsurj : ∀ b : Fin m → F, ∃ x : Fin m → F, ∀ a, finSum m (fun j => A a j * x j) = b a :=
    square_mat_surj_of_inj A hind
  -- Build right inverse `B : Fin m → Fin m → F` (`A * B = I_m`, i.e. `∑_i p (idx i) a * B i b = δ_{a,b}`)
  have hB : ∀ b : Fin m, ∃ col : Fin m → F, ∀ a, finSum m (fun i => p (idx i) a * col i) = if a = b then 1 else 0 :=
    fun b => hsurj (fun a => if a = b then 1 else 0)
  let f : Fin m → Fin m → F := fun i b => Classical.choose (hB b) i
  have hf_right : ∀ a b : Fin m, finSum m (fun i => p (idx i) a * f i b) = if a = b then 1 else 0 :=
    fun a b => Classical.choose_spec (hB b) a
  -- Deduce left inverse `f * A = I_m` from injectivity of `A`!
  have hf_left : ∀ i j : Fin m, finSum m (fun a => f i a * p (idx j) a) = if i = j then 1 else 0 := by
    intro i j
    -- For fixed `j`, check vector `z k := (∑_a f k a * p (idx j) a) - δ_{k, j}` lies in `ker A`!
    let z : Fin m → F := fun k => finSum m (fun a => f k a * p (idx j) a) - (if k = j then 1 else 0)
    have hAz : ∀ a : Fin m, finSum m (fun k => A a k * z k) = 0 := by
      intro a
      have h1 : finSum m (fun k => A a k * z k) =
                finSum m (fun k => p (idx k) a * finSum m (fun b => f k b * p (idx j) b)) -
                finSum m (fun k => p (idx k) a * (if k = j then 1 else 0)) := by
        rw [← finSum_sub]
        apply finSum_congr; intro k; dsimp only [A, z]; rw [Field.mul_sub]
      rw [h1]
      have hleft : finSum m (fun k => p (idx k) a * finSum m (fun b => f k b * p (idx j) b)) = p (idx j) a := by
        have hs : finSum m (fun k => p (idx k) a * finSum m (fun b => f k b * p (idx j) b)) =
                  finSum m (fun k => finSum m (fun b => (p (idx k) a * f k b) * p (idx j) b)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_left]
          apply finSum_congr; intro b; rw [Field.mul_assoc]
        rw [hs, finSum_swap]
        have hm : ∀ b : Fin m, finSum m (fun k => (p (idx k) a * f k b) * p (idx j) b) =
                  if b = a then p (idx j) b else 0 := by
          intro b
          rw [finSum_mul_right, hf_right a b]
          by_cases hba : b = a
          · subst hba; simp [Field.one_mul]
          · have hab : a ≠ b := Ne.symm hba; simp [hab, hba, Field.zero_mul]
        rw [finSum_congr hm, finSum_ite_eq m a (fun b => p (idx j) b)]
      have hright : finSum m (fun k => p (idx k) a * (if k = j then (1 : F) else 0)) = p (idx j) a := by
        have hm : ∀ k : Fin m, p (idx k) a * (if k = j then (1 : F) else 0) =
                  if k = j then p (idx k) a else 0 := by
          intro k; by_cases h : k = j <;> simp [h, Field.mul_one, Field.mul_zero]
        rw [finSum_congr hm, finSum_ite_eq m j (fun k => p (idx k) a)]
      rw [hleft, hright, Field.sub_self]
    have hzi := hind z hAz i
    exact Field.eq_of_sub_eq_zero hzi
  exact ⟨idx, f, hf_left, hf_right⟩

/-- Any `idx : Fin m → Fin R` with a dual basis `f` is automatically injective. -/
theorem basis_idx_inj {R m : Nat} {p : Fin R → Fin m → F} {idx : Fin m → Fin R}
    {f : Fin m → Fin m → F}
    (hdual : ∀ i j : Fin m, finSum m (fun a => f i a * p (idx j) a) = if i = j then 1 else 0) :
    ∀ i j : Fin m, idx i = idx j → i = j := by
  intro i j heq
  apply Classical.byContradiction
  intro hne
  have h1 := hdual i i
  have h2 := hdual i j
  rw [heq] at h1
  rw [h1] at h2
  simp [hne] at h2
  exact Field.one_ne_zero h2

end LinearAlgebra

/-! ## General Order-`d` Tensors, Rank, Symmetric/Waring Rank & Monomial Polarizations -/

section Tensors

variable {F : Type _} [Field F]

abbrev Tensor (F : Type _) (d n : Nat) := (Fin d → Fin n) → F

def pureTensor {d n : Nat} (v : Fin d → Fin n → F) : Tensor F d n :=
  fun idx => finProd d (fun s => v s (idx s))

def symPower {d n : Nat} (v : Fin n → F) : Tensor F d n :=
  fun idx => finProd d (fun s => v (idx s))

def HasTensorRank {d n : Nat} (T : Tensor F d n) (R : Nat) : Prop :=
  ∃ v : Fin R → Fin d → Fin n → F,
    ∀ idx : Fin d → Fin n, T idx = finSum R (fun r => pureTensor (v r) idx)

def HasSymRank {d n : Nat} (T : Tensor F d n) (R : Nat) : Prop :=
  ∃ (c : Fin R → F) (v : Fin R → Fin n → F),
    ∀ idx : Fin d → Fin n, T idx = finSum R (fun r => c r * symPower (d := d) (v r) idx)

theorem hasTensorRank_of_weighted {d n R : Nat} {T : Tensor F (d + 1) n}
    (c : Fin R → F) (v : Fin R → Fin (d + 1) → Fin n → F)
    (hT : ∀ idx, T idx = finSum R (fun r => c r * pureTensor (v r) idx)) :
    HasTensorRank T R := by
  refine ⟨fun r s i => if s.val = 0 then c r * v r s i else v r s i, fun idx => ?_⟩
  rw [hT idx]
  apply finSum_congr; intro r
  unfold pureTensor
  rw [finProd_succ_first, finProd_succ_first]
  dsimp only
  simp only [↓reduceIte]
  have hrest : finProd d (fun s => v r s.succ (idx s.succ)) =
               finProd d (fun s => if s.succ.val = 0 then c r * v r s.succ (idx s.succ) else v r s.succ (idx s.succ)) := by
    apply finProd_congr; intro s; simp [Fin.succ]
  rw [hrest, ← Field.mul_assoc]

theorem hasTensorRank_of_hasSymRank {d n R : Nat} {T : Tensor F (d + 1) n}
    (h : HasSymRank T R) : HasTensorRank T R := by
  obtain ⟨c, v, hT⟩ := h
  exact hasTensorRank_of_weighted c (fun r _ => v r) hT

theorem hasTensorRank_mono {d n R1 R2 : Nat} {T : Tensor F (d + 1) n}
    (h : HasTensorRank T R1) (hle : R1 ≤ R2) : HasTensorRank T R2 := by
  obtain ⟨v, hT⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, R2 = R1 + k := ⟨R2 - R1, by omega⟩
  refine ⟨fun r s i => if hr : r.val < R1 then v ⟨r.val, hr⟩ s i else 0, fun idx => ?_⟩
  rw [hT idx, finSum_add_split R1 k]
  have hleft : finSum R1 (fun r => pureTensor (fun s i =>
      if hr : (⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right R1 k)⟩ : Fin (R1 + k)).val < R1
      then v ⟨r.val, hr⟩ s i else 0) idx) = finSum R1 (fun r => pureTensor (v r) idx) := by
    apply finSum_congr; intro r
    unfold pureTensor; apply finProd_congr; intro s; simp [r.isLt]
  have hright : finSum k (fun j => pureTensor (fun s i =>
      if hr : (⟨R1 + j.val, Nat.add_lt_add_left j.isLt R1⟩ : Fin (R1 + k)).val < R1
      then v ⟨R1 + j.val, hr⟩ s i else 0) idx) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro j; unfold pureTensor
    apply finProd_eq_zero_of_exists (j := ⟨0, Nat.zero_lt_succ d⟩)
    have hnot : ¬ (R1 + j.val < R1) := by omega
    simp [hnot]
  rw [hleft, hright, Field.add_zero]

theorem hasTensorRank_scale {d n R : Nat} {T : Tensor F (d + 1) n} (a : F)
    (h : HasTensorRank T R) : HasTensorRank (fun idx => a * T idx) R := by
  obtain ⟨v, hT⟩ := h
  refine hasTensorRank_of_weighted (fun _ => a) v (fun idx => ?_)
  rw [hT idx, finSum_mul_left]

theorem hasTensorRank_pos_of_ne_zero {d n R : Nat} {T : Tensor F d n}
    (h : HasTensorRank T R) {idx : Fin d → Fin n} (hT : T idx ≠ 0) : 1 ≤ R := by
  cases R with
  | zero =>
    obtain ⟨_, hv⟩ := h
    have hz := hv idx
    simp [finSum] at hz
    exact absurd hz hT
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Count how many modes `s : Fin d` have `idx s = i`. -/
def countVal {n : Nat} : {d : Nat} → (Fin d → Fin n) → Fin n → Nat
  | 0, _, _ => 0
  | d + 1, idx, i =>
    countVal (fun s : Fin d => idx s.castSucc) i + if idx ⟨d, Nat.lt_succ_self d⟩ = i then 1 else 0

theorem countVal_sum {n : Nat} : ∀ {d : Nat} (idx : Fin d → Fin n),
    finSumNat n (fun i => countVal idx i) = d := by
  intro d idx
  induction d with
  | zero =>
    exact finSumNat_zero n
  | succ d ih =>
    let last := idx ⟨d, Nat.lt_succ_self d⟩
    have hpt : ∀ i : Fin n, countVal idx i =
        countVal (fun s : Fin d => idx s.castSucc) i + if i = last then 1 else 0 := by
      intro i
      change countVal (fun s : Fin d => idx s.castSucc) i + (if last = i then 1 else 0) = _
      by_cases h : last = i
      · subst h; simp
      · have h' : i ≠ last := Ne.symm h; simp only [h, h', ↓reduceIte]
    rw [finSumNat_congr hpt, finSumNat_add, ih (fun s => idx s.castSucc),
        finSumNat_ite_eq last (fun _ => 1)]

/-- `countVal` on `Fin.cons` (`consFin j idx'` puts `j` at mode `0` and `idx'` at modes `1..d`). -/
def consFin {d n : Nat} (j : Fin n) (idx : Fin d → Fin n) : Fin (d + 1) → Fin n :=
  fun s => if h : s.val = 0 then j else idx ⟨s.val - 1, by have := s.isLt; omega⟩

theorem consFin_zero {d n : Nat} (j : Fin n) (idx : Fin d → Fin n) :
    consFin j idx ⟨0, Nat.zero_lt_succ d⟩ = j := rfl

theorem consFin_succ {d n : Nat} (j : Fin n) (idx : Fin d → Fin n) (s : Fin d) :
    consFin j idx s.succ = idx s := by
  unfold consFin; simp [Fin.succ]

theorem countVal_consFin {d n : Nat} (j : Fin n) (idx : Fin d → Fin n) (i : Fin n) :
    countVal (consFin j idx) i = countVal idx i + if j = i then 1 else 0 := by
  induction d with
  | zero =>
    simp only [countVal, consFin, Nat.zero_add, ↓reduceDIte]
  | succ d ih =>
    have h1 : countVal (consFin j idx) i =
              countVal (fun s : Fin (d + 1) => consFin j idx s.castSucc) i +
              if consFin j idx ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = i then 1 else 0 := rfl
    have hinit : (fun s : Fin (d + 1) => consFin j idx s.castSucc) =
                 consFin j (fun s : Fin d => idx s.castSucc) := by
      funext s; unfold consFin Fin.castSucc
      by_cases hs : s.val = 0 <;> simp [hs]
    have hlast : consFin j idx ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = idx ⟨d, Nat.lt_succ_self d⟩ := by
      unfold consFin; simp
    rw [h1, hinit, hlast, ih (fun s => idx s.castSucc)]
    simp only [countVal]
    omega

theorem countVal_eq_cardFin {d n : Nat} (idx : Fin d → Fin n) (i : Fin n) :
    countVal idx i = cardFin d (fun s => idx s = i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [countVal, cardFin_succ, ih]
    by_cases h : idx ⟨d, Nat.lt_succ_self d⟩ = i <;> simp [h]

theorem countVal_swapIdx {d n : Nat} (p q : Fin d) (idx : Fin d → Fin n) (i : Fin n) :
    countVal (fun s => idx (swapIdx p q s)) i = countVal idx i := by
  rw [countVal_eq_cardFin, countVal_eq_cardFin]
  exact cardFin_bij (swapIdx p q) (swapIdx p q) (swapIdx_invol p q) (swapIdx_invol p q) (fun s => idx s = i)

theorem symPower_eq_prod_pow {d n : Nat} (v : Fin n → F) (idx : Fin d → Fin n) :
    symPower v idx = finProd n (fun i => Field.pow (v i) (countVal idx i)) := by
  induction d with
  | zero =>
    unfold symPower
    rw [finProd_zero]
    have h1 : ∀ i : Fin n, Field.pow (v i) (countVal (d := 0) idx i) = 1 := fun _ => rfl
    rw [finProd_congr h1, finProd_const_one]
  | succ d ih =>
    unfold symPower
    rw [finProd_succ]
    have hih : finProd d (fun s => v (idx s.castSucc)) =
               finProd n (fun i => Field.pow (v i) (countVal (fun s : Fin d => idx s.castSucc) i)) :=
      ih (fun s => idx s.castSucc)
    rw [hih]
    let last := idx ⟨d, Nat.lt_succ_self d⟩
    cases n with
    | zero => exact Fin.elim0 last
    | succ n' =>
      rw [finProd_split_idx last (fun i => Field.pow (v i) (countVal idx i)),
          finProd_split_idx last (fun i => Field.pow (v i) (countVal (fun s : Fin d => idx s.castSucc) i))]
      have hlast : countVal idx last = countVal (fun s : Fin d => idx s.castSucc) last + 1 := by
        simp [countVal, last]
      rw [hlast, Field.pow_succ]
      have hrest : ∀ k : Fin n',
          Field.pow (v (removeIdx last k)) (countVal idx (removeIdx last k)) =
          Field.pow (v (removeIdx last k)) (countVal (fun s : Fin d => idx s.castSucc) (removeIdx last k)) := by
        intro k
        have hne : last ≠ removeIdx last k := Ne.symm (removeIdx_ne last k)
        have hc : countVal idx (removeIdx last k) = countVal (fun s : Fin d => idx s.castSucc) (removeIdx last k) := by
          simp [countVal, last, hne]
        rw [hc]
      rw [finProd_congr hrest]
      ac_rfl

/-- Polarized monomial tensor `D_{a₀, ..., a_{n-1}}` of order `d` on `F^n`:
`1` at `idx` iff `∀ i, countVal idx i = a i`, else `0`. -/
noncomputable def monomialTensor {d n : Nat} (a : Fin n → Nat) : Tensor F d n :=
  fun idx => @ite F (∀ i : Fin n, countVal idx i = a i) (Classical.propDecidable _) 1 0

theorem monomialTensor_eq_one_iff {d n : Nat} (a : Fin n → Nat) (idx : Fin d → Fin n) :
    monomialTensor (F := F) a idx = 1 ↔ ∀ i : Fin n, countVal idx i = a i := by
  unfold monomialTensor
  by_cases h : ∀ i : Fin n, countVal idx i = a i
  · simp [h]
  · simp [h, Ne.symm Field.one_ne_zero]

theorem monomialTensor_eq_zero_iff {d n : Nat} (a : Fin n → Nat) (idx : Fin d → Fin n) :
    monomialTensor (F := F) a idx = 0 ↔ ¬ ∀ i : Fin n, countVal idx i = a i := by
  unfold monomialTensor
  by_cases h : ∀ i : Fin n, countVal idx i = a i
  · simp [h, Field.one_ne_zero]
  · simp [h]

theorem monomialTensor_swapIdx {d n : Nat} (a : Fin n → Nat) (p q : Fin d) (idx : Fin d → Fin n) :
    monomialTensor (F := F) a (fun s => idx (swapIdx p q s)) = monomialTensor a idx := by
  unfold monomialTensor
  have hiff : (∀ i : Fin n, countVal (fun s => idx (swapIdx p q s)) i = a i) ↔
              (∀ i : Fin n, countVal idx i = a i) := by
    constructor <;> intro h i
    · rw [← countVal_swapIdx p q idx i]; exact h i
    · rw [countVal_swapIdx p q idx i]; exact h i
  by_cases h : ∀ i : Fin n, countVal idx i = a i
  · have h' := hiff.mpr h; simp [h, h']
  · have h' : ¬ ∀ i : Fin n, countVal (fun s => idx (swapIdx p q s)) i = a i := fun x => h (hiff.mp x)
    simp [h, h']

/-- Decrement coordinate `j` of an exponent tuple `a`. -/
def decExp {n : Nat} (a : Fin n → Nat) (j : Fin n) : Fin n → Nat :=
  fun i => if i = j then a j - 1 else a i

/-! ## Mode-0 Contraction, Mode-(0,1) Contraction & Universal `a₀ → 1` Reduction -/

/-- Contract Mode `0` of an order-`(d+1)` tensor with linear form `f : Fin n → F`. -/
def contract0 {d n : Nat} (f : Fin n → F) (T : Tensor F (d + 1) n) : Tensor F d n :=
  fun idx => finSum n (fun j => f j * T (consFin j idx))

/-- Basis contraction `e_j^* ∘₀ T`. -/
def slice0 {d n : Nat} (j : Fin n) (T : Tensor F (d + 1) n) : Tensor F d n :=
  fun idx => T (consFin j idx)

theorem contract0_eq_sum_slice0 {d n : Nat} (f : Fin n → F) (T : Tensor F (d + 1) n) (idx : Fin d → Fin n) :
    contract0 f T idx = finSum n (fun j => f j * slice0 j T idx) := rfl

theorem slice0_monomialTensor_zero {d n : Nat} {a : Fin n → Nat} {j : Fin n} (hj : a j = 0) :
    ∀ idx : Fin d → Fin n, slice0 j (monomialTensor (F := F) a) idx = 0 := by
  intro idx
  unfold slice0
  rw [monomialTensor_eq_zero_iff]
  intro h
  have h1 := h j
  rw [countVal_consFin] at h1
  simp [hj] at h1

theorem slice0_monomialTensor_pos {d n : Nat} {a : Fin n → Nat} {j : Fin n} (hj : 1 ≤ a j) :
    ∀ idx : Fin d → Fin n,
      slice0 j (monomialTensor (F := F) a) idx = monomialTensor (F := F) (decExp a j) idx := by
  intro idx
  unfold slice0 monomialTensor
  have hiff : (∀ i : Fin n, countVal (consFin j idx) i = a i) ↔
              (∀ i : Fin n, countVal idx i = decExp a j i) := by
    constructor <;> intro h i
    · have hi := h i; rw [countVal_consFin] at hi; unfold decExp
      by_cases hij : i = j
      · subst hij; simp at hi ⊢; omega
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji] at hi ⊢; exact hi
    · have hi := h i; rw [countVal_consFin]; unfold decExp at hi
      by_cases hij : i = j
      · subst hij; simp at hi ⊢; omega
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji] at hi ⊢; exact hi
  by_cases h : ∀ i : Fin n, countVal idx i = decExp a j i
  · have h' := hiff.mpr h; simp [h, h']
  · have h' : ¬ ∀ i : Fin n, countVal (consFin j idx) i = a i := fun x => h (hiff.mp x)
    simp [h, h']

theorem contract0_pureTensor {d n : Nat} (f : Fin n → F) (v : Fin (d + 1) → Fin n → F) (idx : Fin d → Fin n) :
    contract0 f (pureTensor v) idx =
      finSum n (fun j => f j * v ⟨0, Nat.zero_lt_succ d⟩ j) *
      pureTensor (fun s => v s.succ) idx := by
  unfold contract0 pureTensor
  rw [← finSum_mul_right]
  apply finSum_congr; intro j
  rw [finProd_succ_first, consFin_zero, ← Field.mul_assoc]
  rfl

/-- **Mode-0 Substitution / Elimination Lemma (`contract0_rank_elim`):**
If `T = ∑_{r=1}^R pureTensor (v r)` (order `d + 2`) and `f : Fin n → F` satisfies
`f · v r 0 = 0` on a subset of size `k = cardFin R (fun r => f · v r 0 = 0)`,
then `HasTensorRank (contract0 f T) (R - k)`! -/
theorem contract0_rank_elim {d n R : Nat} {T : Tensor F (d + 2) n}
    (v : Fin R → Fin (d + 2) → Fin n → F)
    (hT : ∀ idx, T idx = finSum R (fun r => pureTensor (v r) idx))
    (f : Fin n → F) :
    HasTensorRank (contract0 f T) (R - cardFin R (fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0)) := by
  let P : Fin R → Prop := fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) ≠ 0
  have hcompl : cardFin R P = R - cardFin R (fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0) := by
    have hsum := cardFin_add_compl R (fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0)
    have hcongr : cardFin R P = cardFin R (fun r => ¬ (finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0)) :=
      cardFin_congr (fun _ => Iff.rfl)
    omega
  rw [← hcompl]
  obtain ⟨e, heP, heInj, heSurj⟩ := cardFin_enum R P
  refine hasTensorRank_of_weighted
    (fun k => finSum n (fun j => f j * v (e k) ⟨0, Nat.zero_lt_succ (d + 1)⟩ j))
    (fun k s => v (e k) s.succ)
    (fun idx => ?_)
  unfold contract0
  have h1 : finSum n (fun j => f j * T (consFin j idx)) =
            finSum n (fun j => finSum R (fun r => f j * pureTensor (v r) (consFin j idx))) := by
    apply finSum_congr; intro j; rw [hT, ← finSum_mul_left]
  rw [h1, finSum_swap]
  have h2 : ∀ r : Fin R, finSum n (fun j => f j * pureTensor (v r) (consFin j idx)) =
            finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) * pureTensor (fun s => v r s.succ) idx :=
    fun r => contract0_pureTensor f (v r) idx
  rw [finSum_congr h2]
  exact finSum_restrict_pred P _ (fun r hr => by
    have hz : finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0 :=
      Classical.byContradiction hr
    rw [hz, Field.zero_mul]) e heP heInj heSurj

/-- Corollary: `cardFin R (fun r => f · v r 0 = 0) ≤ R - m` whenever `∀ r', HasTensorRank (contract0 f T) r' → m ≤ r'`. -/
theorem contract0_hyperplane_cap {d n R m : Nat} {T : Tensor F (d + 2) n}
    (v : Fin R → Fin (d + 2) → Fin n → F)
    (hT : ∀ idx, T idx = finSum R (fun r => pureTensor (v r) idx))
    (f : Fin n → F)
    (hlb : ∀ r', HasTensorRank (contract0 f T) r' → m ≤ r') :
    cardFin R (fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0) + m ≤ R := by
  have hrank := contract0_rank_elim v hT f
  have hle := hlb _ hrank
  have hleR := cardFin_le R (fun r => finSum n (fun j => f j * v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j) = 0)
  omega

/-- Contracting Mode `0` with `e_j^*` does not increase tensor rank (`d + 2 → d + 1`). -/
theorem slice0_rank_le {d n R : Nat} {T : Tensor F (d + 2) n} (j : Fin n)
    (h : HasTensorRank T R) : HasTensorRank (slice0 j T) R := by
  obtain ⟨v, hT⟩ := h
  refine hasTensorRank_of_weighted
    (fun r => v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ j)
    (fun r s => v r s.succ)
    (fun idx => ?_)
  unfold slice0
  rw [hT]
  apply finSum_congr; intro r
  unfold pureTensor
  rw [finProd_succ_first, consFin_zero]
  rfl

/-- **Universal Characteristic-Free `a₀ → 1` Reduction (`monomial_rank_reduce_coord`):**
Over EVERY field `F`, contracting the first `k` modes by `e_j^*` shows
`HasTensorRank D_{a + k e_j} R → HasTensorRank D_a R` (provided `d ≥ 1`). -/
theorem monomial_rank_reduce_coord {n : Nat} (j : Fin n) :
    ∀ {d k R : Nat} (a : Fin n → Nat),
      1 ≤ a j →
      HasTensorRank (monomialTensor (F := F) (d := d + 1 + k) (fun i => if i = j then a j + k else a i)) R →
      HasTensorRank (monomialTensor (F := F) (d := d + 1) a) R := by
  intro d k
  induction k with
  | zero =>
    intro R a _ h
    have heq : (fun i => if i = j then a j + 0 else a i) = a := by
      funext i; by_cases hi : i = j <;> simp [hi]
    rw [heq] at h; exact h
  | succ k ih =>
    intro R a haj h
    have hstep : HasTensorRank (slice0 j (monomialTensor (F := F) (d := (d + 1 + k) + 1)
        (fun i => if i = j then a j + (k + 1) else a i))) R := by
      obtain ⟨v, hT⟩ := h
      refine ⟨fun r s i =>
          if s.val = 0 then v r ⟨0, by omega⟩ j * v r s.succ i else v r s.succ i,
          fun idx => ?_⟩
      unfold slice0
      rw [hT]
      apply finSum_congr; intro r
      unfold pureTensor
      change finProd ((d + 1 + k) + 1) (fun s => v r s (consFin j idx s)) = _
      rw [finProd_succ_first (d + 1 + k), consFin_zero]
      -- Split LHS `finProd (d + 1 + k)` at mode `0` via `d + 1 + k = (d + k) + 1`!
      have hgen : ∀ (m : Nat) (c : F) (w : Fin (m + 1) → F),
          c * finProd (m + 1) w =
          finProd (m + 1) (fun s => if s.val = 0 then c * w s else w s) := by
        intro m c w
        rw [finProd_succ_first, finProd_succ_first]
        dsimp only
        simp only [↓reduceIte]
        have hrest : finProd m (fun s => w s.succ) =
                     finProd m (fun s => if s.succ.val = 0 then c * w s.succ else w s.succ) := by
          apply finProd_congr; intro s; simp [Fin.succ]
        rw [hrest, ← Field.mul_assoc]
      have hcast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (f1 : Fin m1 → F) (f2 : Fin m2 → F),
          (∀ s : Fin m1, f1 s = f2 ⟨s.val, hm ▸ s.isLt⟩) → finProd m1 f1 = finProd m2 f2 := by
        intro m1 m2 hm; subst hm; intro f1 f2 hf; exact finProd_congr hf
      have hm : d + 1 + k = (d + k) + 1 := by omega
      have h1 : finProd (d + 1 + k) (fun s => v r s.succ (consFin j idx s.succ)) =
                finProd ((d + k) + 1) (fun s => v r ⟨s.val + 1, by have := s.isLt; omega⟩ (idx ⟨s.val, by have := s.isLt; omega⟩)) :=
        hcast (d + 1 + k) ((d + k) + 1) hm _ _ (fun s => by rw [consFin_succ]; rfl)
      have h2 : finProd (d + 1 + k) (fun s => (if s.val = 0 then v r ⟨0, by omega⟩ j * v r s.succ (idx s) else v r s.succ (idx s))) =
                finProd ((d + k) + 1) (fun s => if s.val = 0 then v r ⟨0, by omega⟩ j * v r ⟨s.val + 1, by have := s.isLt; omega⟩ (idx ⟨s.val, by have := s.isLt; omega⟩)
                                                else v r ⟨s.val + 1, by have := s.isLt; omega⟩ (idx ⟨s.val, by have := s.isLt; omega⟩)) :=
        hcast (d + 1 + k) ((d + k) + 1) hm _ _ (fun s => rfl)
      rw [h1, hgen, ← h2]
    have hpos : 1 ≤ (fun i => if i = j then a j + (k + 1) else a i) j := by simp; omega
    have hsl : slice0 j (monomialTensor (F := F) (d := d + 1 + (k + 1)) (fun i => if i = j then a j + (k + 1) else a i)) =
               monomialTensor (F := F) (d := d + 1 + k) (fun i => if i = j then a j + k else a i) := by
      funext idx
      rw [slice0_monomialTensor_pos hpos]
      have hdec : decExp (fun i => if i = j then a j + (k + 1) else a i) j =
                  (fun i => if i = j then a j + k else a i) := by
        funext i; unfold decExp
        by_cases hi : i = j <;> simp [hi]
      rw [hdec]
    rw [hsl] at hstep
    exact ih a haj hstep

/-- **Mode-(0,1) Bilinear Contraction (`contract01`):**
Contract Modes `0` and `1` of an order-`(d+2)` tensor with a bilinear form `g : Fin n → Fin n → F`. -/
def contract01 {d n : Nat} (g : Fin n → Fin n → F) (T : Tensor F (d + 2) n) : Tensor F d n :=
  fun idx => finSum n (fun i => finSum n (fun j => g i j * T (consFin i (consFin j idx))))

theorem contract01_pureTensor {d n : Nat} (g : Fin n → Fin n → F)
    (v : Fin (d + 2) → Fin n → F) (idx : Fin d → Fin n) :
    contract01 g (pureTensor v) idx =
      finSum n (fun i => finSum n (fun j => g i j * (v ⟨0, Nat.zero_lt_succ (d + 1)⟩ i * v ⟨1, by omega⟩ j))) *
      pureTensor (fun s => v s.succ.succ) idx := by
  unfold contract01 pureTensor
  rw [← finSum_mul_right]
  apply finSum_congr; intro i
  rw [← finSum_mul_right]
  apply finSum_congr; intro j
  rw [finProd_succ_first, consFin_zero, finProd_succ_first]
  have h1 : consFin i (consFin j idx) (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ = j := by
    rw [consFin_succ, consFin_zero]
  have h2 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ = (⟨1, by omega⟩ : Fin (d + 2)) := rfl
  rw [h1, h2]
  have h3 : finProd d (fun s => v s.succ.succ (consFin i (consFin j idx) s.succ.succ)) =
            finProd d (fun s => v s.succ.succ (idx s)) := by
    apply finProd_congr; intro s; rw [consFin_succ, consFin_succ]
  rw [h3]
  dsimp only
  rw [Field.mul_assoc, Field.mul_assoc]

/-- **Mode-(0,1) Substitution / Elimination Lemma (`contract01_rank_elim`):**
For an order-`(d+3)` tensor `T = ∑_{r=1}^R pureTensor (v r)` and bilinear form `g`,
eliminating all `r` with `⟨g, v r 0 ⊗ v r 1⟩ = 0` yields `HasTensorRank (contract01 g T) (R - k)`. -/
theorem contract01_rank_elim {d n R : Nat} {T : Tensor F (d + 3) n}
    (v : Fin R → Fin (d + 3) → Fin n → F)
    (hT : ∀ idx, T idx = finSum R (fun r => pureTensor (v r) idx))
    (g : Fin n → Fin n → F) :
    HasTensorRank (contract01 g T)
      (R - cardFin R (fun r =>
        finSum n (fun i => finSum n (fun j =>
          g i j * (v r ⟨0, Nat.zero_lt_succ (d + 2)⟩ i * v r ⟨1, by omega⟩ j))) = 0)) := by
  let sc : Fin R → F := fun r =>
    finSum n (fun i => finSum n (fun j =>
      g i j * (v r ⟨0, Nat.zero_lt_succ (d + 2)⟩ i * v r ⟨1, by omega⟩ j)))
  let P : Fin R → Prop := fun r => sc r ≠ 0
  have hcompl : cardFin R P = R - cardFin R (fun r => sc r = 0) := by
    have hsum := cardFin_add_compl R (fun r => sc r = 0)
    have hcongr : cardFin R P = cardFin R (fun r => ¬ (sc r = 0)) := cardFin_congr (fun _ => Iff.rfl)
    omega
  rw [← hcompl]
  obtain ⟨e, heP, heInj, heSurj⟩ := cardFin_enum R P
  refine hasTensorRank_of_weighted
    (fun k => sc (e k))
    (fun k s => v (e k) s.succ.succ)
    (fun idx => ?_)
  unfold contract01
  have h1 : finSum n (fun i => finSum n (fun j => g i j * T (consFin i (consFin j idx)))) =
            finSum n (fun i => finSum R (fun r => finSum n (fun j => g i j * pureTensor (v r) (consFin i (consFin j idx))))) := by
    apply finSum_congr; intro i
    have hi : finSum n (fun j => g i j * T (consFin i (consFin j idx))) =
              finSum n (fun j => finSum R (fun r => g i j * pureTensor (v r) (consFin i (consFin j idx)))) := by
      apply finSum_congr; intro j; rw [hT, ← finSum_mul_left]
    rw [hi, finSum_swap]
  rw [h1, finSum_swap]
  have h2 : ∀ r : Fin R,
      finSum n (fun i => finSum n (fun j => g i j * pureTensor (v r) (consFin i (consFin j idx)))) =
      sc r * pureTensor (fun s => v r s.succ.succ) idx :=
    fun r => contract01_pureTensor g (v r) idx
  rw [finSum_congr h2]
  exact finSum_restrict_pred P _ (fun r hr => by
    have hz : sc r = 0 := Classical.byContradiction hr
    rw [hz, Field.zero_mul]) e heP heInj heSurj

/-- Corollary: hyperplane cap for Mode-(0,1) bilinear contractions. -/
theorem contract01_hyperplane_cap {d n R m : Nat} {T : Tensor F (d + 3) n}
    (v : Fin R → Fin (d + 3) → Fin n → F)
    (hT : ∀ idx, T idx = finSum R (fun r => pureTensor (v r) idx))
    (g : Fin n → Fin n → F)
    (hlb : ∀ r', HasTensorRank (contract01 g T) r' → m ≤ r') :
    cardFin R (fun r =>
      finSum n (fun i => finSum n (fun j =>
        g i j * (v r ⟨0, Nat.zero_lt_succ (d + 2)⟩ i * v r ⟨1, by omega⟩ j))) = 0) + m ≤ R := by
  have hrank := contract01_rank_elim v hT g
  have hle := hlb _ hrank
  have hleR := cardFin_le R (fun r =>
    finSum n (fun i => finSum n (fun j =>
      g i j * (v r ⟨0, Nat.zero_lt_succ (d + 2)⟩ i * v r ⟨1, by omega⟩ j))) = 0)
  omega

/-- Dropping a term `r0` whose tail `pureTensor (fun s => v r0 s.succ.succ)` is identically zero. -/
theorem hasTensorRank_drop_zero_tail {d n R : Nat} {T : Tensor F (d + 2) n}
    (v : Fin (R + 1) → Fin (d + 2) → Fin n → F)
    (hT : ∀ idx, T idx = finSum (R + 1) (fun r => pureTensor (v r) idx))
    (r0 : Fin (R + 1))
    (hzero : ∀ idx : Fin d → Fin n, pureTensor (fun s => v r0 s.succ.succ) idx = 0) :
    HasTensorRank T R := by
  refine ⟨fun k => v (removeIdx r0 k), fun idx => ?_⟩
  rw [hT idx, finSum_split_idx r0]
  have hz : pureTensor (v r0) idx = 0 := by
    unfold pureTensor
    rw [finProd_succ_first, finProd_succ_first]
    have htail : finProd d (fun s => v r0 s.succ.succ (idx s.succ.succ)) = 0 :=
      hzero (fun s => idx s.succ.succ)
    rw [htail, Field.mul_zero, Field.mul_zero]
  rw [hz, Field.zero_add]

end Tensors

end MonomialRank

