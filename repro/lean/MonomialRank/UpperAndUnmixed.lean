import MonomialRank.Tensor

/-!
# Zero-Sum Vandermonde Rational Upper Bound & Lower-Unitriangular Unmixed-Support Lower Bound

Pure-`Init` Lean `4.37.0` proofs for `MonomialRank`:
1. Divided-difference & Lagrange interpolation power-sum identities (`divDiff_pow_lt`,
   `divDiff_pow_eq`, `divDiff_pow_succ`) over every field `F`.
2. **Zero-Sum Vandermonde Rational Upper Bound (`monomial_waring_ub_zero_sum`):**
   Over ANY field `F` admitting zero-sum distinct tuples `t i : Fin (b i + 1) → F`,
   `HasSymRank D_{1, b₁, ..., b_k} (∏_i (b_i + 1))` with exact coefficient `1` and zero `d!` denominators.
3. **Explicit `QRat` instance (`monomial_waring_ub_qrat`):**
   Using `t = (1, 2, ..., b, -triSum b)` over `QRat` for ALL `k ≥ 1` and ALL `b_i ≥ 1`.
4. **Lower-Unitriangular Unmixed-Support Lower Bound (`monomial_unmixed_rank_lb` & `monomial_sym_rank_lb`):**
   Over EVERY field `F` (arbitrary characteristic), every unmixed-support (in particular every symmetric/Waring)
   decomposition of `D_{a₀, b₁, ..., b_k}` (`a₀ ≥ 1`) has length `R ≥ ∏_i (b_i + 1)`.
5. **Corollary (`monomial_sym_rank_exact_qrat`):**
   Over `QRat`, the exact Waring rank of `D_{1, b₁, ..., b_k}` is `∏_i (b_i + 1)` for all `b_i ≥ 1`.
-/

namespace MonomialRank

section DividedDifferences

variable {F : Type _} [Field F]

def lagrangeWeight (a : Nat) (t : Fin (a + 1) → F) (j : Fin (a + 1)) : F :=
  Field.inv (finProd a (fun l => t j - t (removeIdx j l)))

def divDiff (a : Nat) (t : Fin (a + 1) → F) (f : F → F) : F :=
  finSum (a + 1) (fun j => lagrangeWeight a t j * f (t j))

theorem divDiff_zero (t : Fin 1 → F) (f : F → F) :
    divDiff 0 t f = f (t ⟨0, Nat.zero_lt_one⟩) := by
  unfold divDiff lagrangeWeight
  simp only [finSum, finProd, Field.zero_add]
  have hinv : Field.inv (1 : F) = 1 := by
    have h := Field.mul_inv_cancel (1 : F) Field.one_ne_zero
    rw [Field.one_mul] at h; exact h
  rw [hinv, Field.one_mul]

theorem lagrangeWeight_den_ne_zero {a : Nat} {t : Fin (a + 1) → F}
    (hdist : ∀ i j : Fin (a + 1), i ≠ j → t i ≠ t j) (j : Fin (a + 1)) :
    finProd a (fun l => t j - t (removeIdx j l)) ≠ 0 := by
  apply finProd_ne_zero
  intro l hsub
  have heq := Field.eq_of_sub_eq_zero hsub
  exact hdist j (removeIdx j l) (Ne.symm (removeIdx_ne j l)) heq

theorem lagrangeWeight_castSucc {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (j : Fin (a + 1)) :
    lagrangeWeight (a + 1) t j.castSucc * (t j.castSucc - t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩) =
    lagrangeWeight a (fun i => t i.castSucc) j := by
  unfold lagrangeWeight
  have hsplit :
      finProd (a + 1) (fun l => t j.castSucc - t (removeIdx j.castSucc l)) =
      finProd a (fun l => t j.castSucc - t (removeIdx j l).castSucc) *
      (t j.castSucc - t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩) := by
    rw [finProd_succ]
    have hlast : removeIdx j.castSucc ⟨a, Nat.lt_succ_self a⟩ = ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ := by
      apply Fin.ext; unfold removeIdx Fin.castSucc
      have hnot : ¬ (a < j.val) := by have := j.isLt; omega
      simp [hnot]
    rw [hlast]
    congr 1
    apply finProd_congr; intro l
    congr 2; apply Fin.ext; unfold removeIdx Fin.castSucc
    by_cases hl : l.val < j.val <;> simp [hl]
  let P := finProd a (fun l => t j.castSucc - t (removeIdx j l).castSucc)
  let Q := t j.castSucc - t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩
  have hP : P ≠ 0 := lagrangeWeight_den_ne_zero (a := a) (t := fun i => t i.castSucc)
    (fun i1 i2 hne => hdist i1.castSucc i2.castSucc (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))) j
  have hQ : Q ≠ 0 := by
    intro hz; have heq := Field.eq_of_sub_eq_zero hz
    apply hdist j.castSucc ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ _ heq
    intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; have := j.isLt; omega
  have hPQ : P * Q ≠ 0 := Field.mul_ne_zero hP hQ
  change Field.inv (finProd (a + 1) (fun l => t j.castSucc - t (removeIdx j.castSucc l))) * Q = Field.inv P
  rw [hsplit]
  apply Field.mul_left_cancel hP
  rw [Field.mul_inv_cancel P hP]
  have h1 : P * (Field.inv (P * Q) * Q) = (P * Q) * Field.inv (P * Q) := by ac_rfl
  rw [h1, Field.mul_inv_cancel (P * Q) hPQ]

/-- **1-Point Shift Identity (`divDiff_shift`):**
`((x - t_{a+1}) * g)[t₀, ..., t_{a+1}] = g[t₀, ..., t_a]`. -/
theorem divDiff_shift {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (g : F → F) :
    divDiff (a + 1) t (fun x => (x - t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩) * g x) =
    divDiff a (fun i => t i.castSucc) g := by
  unfold divDiff
  rw [finSum_succ]
  have hlast : lagrangeWeight (a + 1) t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ *
      ((t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ - t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩) *
        g (t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩)) = 0 := by
    rw [Field.sub_self, Field.zero_mul, Field.mul_zero]
  rw [hlast, Field.add_zero]
  apply finSum_congr; intro j
  rw [← Field.mul_assoc, lagrangeWeight_castSucc hdist j]

/-- Symmetrically, `((x - t₀) * g)[t₀, ..., t_{a+1}] = g[t₁, ..., t_{a+1}]`. -/
theorem lagrangeWeight_succ {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (j : Fin (a + 1)) :
    lagrangeWeight (a + 1) t j.succ * (t j.succ - t ⟨0, Nat.zero_lt_succ (a + 1)⟩) =
    lagrangeWeight a (fun i => t i.succ) j := by
  unfold lagrangeWeight
  have hsplit :
      finProd (a + 1) (fun l => t j.succ - t (removeIdx j.succ l)) =
      (t j.succ - t ⟨0, Nat.zero_lt_succ (a + 1)⟩) *
      finProd a (fun l => t j.succ - t (removeIdx j l).succ) := by
    rw [finProd_succ_first]
    have hfirst : removeIdx j.succ ⟨0, Nat.zero_lt_succ a⟩ = ⟨0, Nat.zero_lt_succ (a + 1)⟩ := by
      apply Fin.ext; unfold removeIdx Fin.succ; simp
    rw [hfirst]
    congr 1
    apply finProd_congr; intro l
    congr 2; apply Fin.ext; unfold removeIdx Fin.succ
    by_cases hl : l.val < j.val
    · have hl' : l.val + 1 < j.val + 1 := by omega
      simp [hl, hl']
    · have hl' : ¬ (l.val + 1 < j.val + 1) := by omega
      simp [hl, hl']
  let P := finProd a (fun l => t j.succ - t (removeIdx j l).succ)
  let Q := t j.succ - t ⟨0, Nat.zero_lt_succ (a + 1)⟩
  have hP : P ≠ 0 := lagrangeWeight_den_ne_zero (a := a) (t := fun i => t i.succ)
    (fun i1 i2 hne => hdist i1.succ i2.succ (fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega)))) j
  have hQ : Q ≠ 0 := by
    intro hz; have heq := Field.eq_of_sub_eq_zero hz
    apply hdist j.succ ⟨0, Nat.zero_lt_succ (a + 1)⟩ _ heq
    intro h; have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega
  have hQP : Q * P ≠ 0 := Field.mul_ne_zero hQ hP
  change Field.inv (finProd (a + 1) (fun l => t j.succ - t (removeIdx j.succ l))) * Q = Field.inv P
  rw [hsplit]
  apply Field.mul_left_cancel hP
  rw [Field.mul_inv_cancel P hP]
  have h1 : P * (Field.inv (Q * P) * Q) = (Q * P) * Field.inv (Q * P) := by ac_rfl
  rw [h1, Field.mul_inv_cancel (Q * P) hQP]

theorem divDiff_shift_first {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (g : F → F) :
    divDiff (a + 1) t (fun x => (x - t ⟨0, Nat.zero_lt_succ (a + 1)⟩) * g x) =
    divDiff a (fun i => t i.succ) g := by
  unfold divDiff
  rw [finSum_succ_first]
  have h0 : lagrangeWeight (a + 1) t ⟨0, Nat.zero_lt_succ (a + 1)⟩ *
      ((t ⟨0, Nat.zero_lt_succ (a + 1)⟩ - t ⟨0, Nat.zero_lt_succ (a + 1)⟩) *
        g (t ⟨0, Nat.zero_lt_succ (a + 1)⟩)) = 0 := by
    rw [Field.sub_self, Field.zero_mul, Field.mul_zero]
  rw [h0, Field.zero_add]
  apply finSum_congr; intro j
  rw [← Field.mul_assoc, lagrangeWeight_succ hdist j]

/-- **Two-Endpoint Recursion (`divDiff_two_end`):**
`(t_{a+1} - t₀) * f[t₀, ..., t_{a+1}] = f[t₁, ..., t_{a+1}] - f[t₀, ..., t_a]`. -/
theorem divDiff_two_end {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (f : F → F) :
    (t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ - t ⟨0, Nat.zero_lt_succ (a + 1)⟩) * divDiff (a + 1) t f =
    divDiff a (fun i => t i.succ) f - divDiff a (fun i => t i.castSucc) f := by
  rw [← divDiff_shift_first hdist f, ← divDiff_shift hdist f]
  unfold divDiff
  rw [← finSum_sub, ← finSum_mul_left]
  apply finSum_congr; intro j
  let tj := t j
  let t0 := t ⟨0, Nat.zero_lt_succ (a + 1)⟩
  let tn := t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩
  let w := lagrangeWeight (a + 1) t j
  change (tn - t0) * (w * f tj) = w * ((tj - t0) * f tj) - w * ((tj - tn) * f tj)
  rw [← Field.mul_sub, ← Field.sub_mul]
  have hsub : (tj - t0) - (tj - tn) = tn - t0 := by
    rw [Field.sub_eq_add_neg, Field.neg_sub, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
    have h1 : tj + -t0 + (tn + -tj) = (tj + -tj) + (tn + -t0) := by ac_rfl
    rw [h1, Field.add_neg_cancel, Field.zero_add, ← Field.sub_eq_add_neg]
  rw [hsub]; ac_rfl

/-- Constant divided difference vanishes for `a ≥ 1`. -/
theorem divDiff_const_zero :
    ∀ (a : Nat) (t : Fin (a + 2) → F),
      (∀ i j, i ≠ j → t i ≠ t j) →
      divDiff (a + 1) t (fun _ => (1 : F)) = 0 := by
  intro a
  induction a with
  | zero =>
    intro t hdist
    have hne : t ⟨1, by omega⟩ - t ⟨0, by omega⟩ ≠ 0 := by
      intro hz
      exact hdist ⟨1, by omega⟩ ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (Field.eq_of_sub_eq_zero hz)
    have hrec := divDiff_two_end hdist (fun _ => (1 : F))
    rw [divDiff_zero, divDiff_zero, Field.sub_self] at hrec
    rcases Field.mul_eq_zero hrec with h | h
    · exact absurd h hne
    · exact h
  | succ a ih =>
    intro t hdist
    have hne : t ⟨a + 2, by omega⟩ - t ⟨0, by omega⟩ ≠ 0 := by
      intro hz
      exact hdist ⟨a + 2, by omega⟩ ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (Field.eq_of_sub_eq_zero hz)
    have hrec := divDiff_two_end hdist (fun _ => (1 : F))
    have h1 := ih (fun i => t i.succ) (fun i j hij => hdist i.succ j.succ (fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega))))
    have h2 := ih (fun i => t i.castSucc) (fun i j hij => hdist i.castSucc j.castSucc
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))))
    rw [h1, h2, Field.sub_self] at hrec
    rcases Field.mul_eq_zero hrec with h | h
    · exact absurd h hne
    · exact h

/-- Power recursion: `X^{m+1}[t₀..t_{a+1}] = t_{a+1} * X^m[t₀..t_{a+1}] + X^m[t₀..t_a]`. -/
theorem divDiff_pow_step {a : Nat} {t : Fin (a + 2) → F}
    (hdist : ∀ i j : Fin (a + 2), i ≠ j → t i ≠ t j) (m : Nat) :
    divDiff (a + 1) t (fun x => Field.pow x (m + 1)) =
    t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩ * divDiff (a + 1) t (fun x => Field.pow x m) +
    divDiff a (fun i => t i.castSucc) (fun x => Field.pow x m) := by
  have hsh := divDiff_shift hdist (fun x => Field.pow x m)
  rw [← hsh]
  unfold divDiff
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr; intro j
  let tj := t j
  let tn := t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩
  let w := lagrangeWeight (a + 1) t j
  change w * (Field.pow tj m * tj) = tn * (w * Field.pow tj m) + w * ((tj - tn) * Field.pow tj m)
  have h1 : tn * (w * Field.pow tj m) + w * ((tj - tn) * Field.pow tj m) =
            w * ((tn + (tj - tn)) * Field.pow tj m) := by
    rw [Field.right_distrib, Field.left_distrib]; ac_rfl
  rw [h1, Field.add_comm tn (tj - tn), Field.sub_add_cancel, Field.mul_comm tj (Field.pow tj m)]

/-- All three Lagrange power-sum identities proved simultaneously by induction on `m`! -/
theorem divDiff_pow_lt :
    ∀ (m a : Nat) (t : Fin (a + 1) → F),
      (∀ i j, i ≠ j → t i ≠ t j) → m < a →
      divDiff a t (fun x => Field.pow x m) = 0 := by
  intro m
  induction m with
  | zero =>
    intro a t hdist hlt
    cases a with
    | zero => omega
    | succ a' => exact divDiff_const_zero a' t hdist
  | succ m ih =>
    intro a t hdist hlt
    cases a with
    | zero => omega
    | succ a' =>
      rw [divDiff_pow_step hdist m]
      have h1 := ih (a' + 1) t hdist (by omega)
      have h2 := ih a' (fun i => t i.castSucc)
        (fun i j hij => hdist i.castSucc j.castSucc (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))))
        (by omega)
      rw [h1, h2, Field.mul_zero, Field.add_zero]

theorem divDiff_pow_eq :
    ∀ (a : Nat) (t : Fin (a + 1) → F),
      (∀ i j, i ≠ j → t i ≠ t j) →
      divDiff a t (fun x => Field.pow x a) = 1 := by
  intro a
  induction a with
  | zero =>
    intro t _; rw [divDiff_zero]; rfl
  | succ a ih =>
    intro t hdist
    rw [divDiff_pow_step hdist a]
    have h1 := divDiff_pow_lt a (a + 1) t hdist (Nat.lt_succ_self a)
    have h2 := ih (fun i => t i.castSucc)
      (fun i j hij => hdist i.castSucc j.castSucc (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))))
    rw [h1, h2, Field.mul_zero, Field.zero_add]

theorem divDiff_pow_succ :
    ∀ (a : Nat) (t : Fin (a + 1) → F),
      (∀ i j, i ≠ j → t i ≠ t j) →
      divDiff a t (fun x => Field.pow x (a + 1)) = finSum (a + 1) t := by
  intro a
  induction a with
  | zero =>
    intro t _
    rw [divDiff_zero, Field.pow_one]
    simp only [finSum, Field.zero_add]
  | succ a ih =>
    intro t hdist
    rw [divDiff_pow_step hdist (a + 1)]
    have h1 := divDiff_pow_eq (a + 1) t hdist
    have h2 := ih (fun i => t i.castSucc)
      (fun i j hij => hdist i.castSucc j.castSucc (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))))
    rw [h1, h2, Field.mul_one, finSum_succ (a + 1) t, Field.add_comm (t ⟨a + 1, Nat.lt_succ_self (a + 1)⟩)]

end DividedDifferences

/-! ## General Zero-Sum Vandermonde Rational Upper Bound (`monomial_waring_ub_zero_sum`) -/

section ZeroSumUpperBound

variable {F : Type _} [Field F]

/-- Exponent tuple `(a0, b 0, b 1, ..., b (k-1)) : Fin (k + 1) → Nat`. -/
def consExp {k : Nat} (a0 : Nat) (b : Fin k → Nat) : Fin (k + 1) → Nat :=
  fun i => if h : i.val = 0 then a0 else b ⟨i.val - 1, by have := i.isLt; omega⟩

theorem consExp_zero {k : Nat} (a0 : Nat) (b : Fin k → Nat) :
    consExp a0 b ⟨0, Nat.zero_lt_succ k⟩ = a0 := rfl

theorem consExp_succ {k : Nat} (a0 : Nat) (b : Fin k → Nat) (i : Fin k) :
    consExp a0 b i.succ = b i := by
  unfold consExp; simp [Fin.succ]

/-- Product-indexed Lagrange weights & evaluation points for `k` non-pivot variables. -/
def prodWeight : (k : Nat) → (b : Fin k → Nat) → ((i : Fin k) → Fin (b i + 1) → F) →
    Fin (finProdNat k (fun i => b i + 1)) → F
  | 0, _, _, _ => 1
  | k + 1, b, t, r =>
    let p := finToProd (finProdNat k (fun i => b i.castSucc + 1)) (b ⟨k, Nat.lt_succ_self k⟩ + 1) r
    prodWeight k (fun i => b i.castSucc) (fun i => t i.castSucc) p.1 *
    lagrangeWeight (b ⟨k, Nat.lt_succ_self k⟩) (t ⟨k, Nat.lt_succ_self k⟩) p.2

def prodVec : (k : Nat) → (b : Fin k → Nat) → ((i : Fin k) → Fin (b i + 1) → F) →
    Fin (finProdNat k (fun i => b i + 1)) → Fin (k + 1) → F
  | 0, _, _, _, _ => 1
  | k + 1, b, t, r, coord =>
    let p := finToProd (finProdNat k (fun i => b i.castSucc + 1)) (b ⟨k, Nat.lt_succ_self k⟩ + 1) r
    if h : coord.val < k + 1 then
      prodVec k (fun i => b i.castSucc) (fun i => t i.castSucc) p.1 ⟨coord.val, h⟩
    else
      t ⟨k, Nat.lt_succ_self k⟩ p.2

theorem prodVec_zero : ∀ (k : Nat) (b : Fin k → Nat) (t : (i : Fin k) → Fin (b i + 1) → F)
    (r : Fin (finProdNat k (fun i => b i + 1))),
    prodVec k b t r ⟨0, Nat.zero_lt_succ k⟩ = 1 := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro b t r
    simp only [prodVec]
    have h0 : 0 < k + 1 := Nat.zero_lt_succ k
    simp only [h0, ↓reduceDIte]
    exact ih (fun i => b i.castSucc) (fun i => t i.castSucc) _

theorem prodSum_factor :
    ∀ (k : Nat) (b : Fin k → Nat) (t : (i : Fin k) → Fin (b i + 1) → F) (m : Fin k → Nat),
      finSum (finProdNat k (fun i => b i + 1))
        (fun r => prodWeight k b t r * finProd k (fun i => Field.pow (prodVec k b t r i.succ) (m i))) =
      finProd k (fun i => divDiff (b i) (t i) (fun x => Field.pow x (m i))) := by
  intro k
  induction k with
  | zero =>
    intro b t m
    simp only [finProdNat, finSum, prodWeight, finProd, Field.zero_add, Field.mul_one]
  | succ k ih =>
    intro b t m
    let M := finProdNat k (fun i => b i.castSucc + 1)
    let N := b ⟨k, Nat.lt_succ_self k⟩ + 1
    change finSum (M * N) (fun r => prodWeight (k + 1) b t r *
      finProd (k + 1) (fun i => Field.pow (prodVec (k + 1) b t r i.succ) (m i))) = _
    -- Rewrite `finSum (M * N)` via `finSum_prod`!
    have hsplit : finSum (M * N) (fun r => prodWeight (k + 1) b t r *
        finProd (k + 1) (fun i => Field.pow (prodVec (k + 1) b t r i.succ) (m i))) =
      finSum M (fun r1 => finSum N (fun r2 =>
        (prodWeight k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 *
          finProd k (fun i => Field.pow (prodVec k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 i.succ) (m i.castSucc))) *
        (lagrangeWeight (b ⟨k, Nat.lt_succ_self k⟩) (t ⟨k, Nat.lt_succ_self k⟩) r2 *
          Field.pow (t ⟨k, Nat.lt_succ_self k⟩ r2) (m ⟨k, Nat.lt_succ_self k⟩)))) := by
      rw [finSum_prod M N]
      apply finSum_congr; intro r
      let p := finToProd M N r
      change prodWeight (k + 1) b t r *
        finProd (k + 1) (fun i => Field.pow (prodVec (k + 1) b t r i.succ) (m i)) = _
      simp only [prodWeight, finProd_succ]
      have hlast_vec : prodVec (k + 1) b t r (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
                       t ⟨k, Nat.lt_succ_self k⟩ p.2 := by
        have hnot : ¬ ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ.val < k + 1) := by simp [Fin.succ]
        change (if h : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ.val < k + 1
                then prodVec k (fun j => b j.castSucc) (fun j => t j.castSucc) p.1 ⟨_, h⟩
                else t ⟨k, Nat.lt_succ_self k⟩ p.2) = t ⟨k, Nat.lt_succ_self k⟩ p.2
        simp only [hnot, ↓reduceDIte]
      have hinit_vec : ∀ i : Fin k,
          prodVec (k + 1) b t r i.castSucc.succ =
          prodVec k (fun j => b j.castSucc) (fun j => t j.castSucc) p.1 i.succ := by
        intro i
        have hlt : i.castSucc.succ.val < k + 1 := Nat.succ_lt_succ i.isLt
        change (if h : i.castSucc.succ.val < k + 1
                then prodVec k (fun j => b j.castSucc) (fun j => t j.castSucc) p.1 ⟨i.castSucc.succ.val, h⟩
                else t ⟨k, Nat.lt_succ_self k⟩ p.2) = _
        simp only [hlt, ↓reduceDIte]; rfl
      rw [hlast_vec, finProd_congr (fun i => by rw [hinit_vec i])]
      dsimp only [p]; ac_rfl
    rw [hsplit]
    have hfactor : ∀ r1 : Fin M,
        finSum N (fun r2 =>
          (prodWeight k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 *
            finProd k (fun i => Field.pow (prodVec k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 i.succ) (m i.castSucc))) *
          (lagrangeWeight (b ⟨k, Nat.lt_succ_self k⟩) (t ⟨k, Nat.lt_succ_self k⟩) r2 *
            Field.pow (t ⟨k, Nat.lt_succ_self k⟩ r2) (m ⟨k, Nat.lt_succ_self k⟩))) =
        (prodWeight k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 *
          finProd k (fun i => Field.pow (prodVec k (fun i => b i.castSucc) (fun i => t i.castSucc) r1 i.succ) (m i.castSucc))) *
        divDiff (b ⟨k, Nat.lt_succ_self k⟩) (t ⟨k, Nat.lt_succ_self k⟩)
          (fun x => Field.pow x (m ⟨k, Nat.lt_succ_self k⟩)) := by
      intro r1; rw [finSum_mul_left]; rfl
    rw [finSum_congr hfactor, finSum_mul_right, ih, finProd_succ]

/-- **Zero-Sum Vandermonde Rational Upper Bound (`monomial_waring_ub_zero_sum`):**
Over EVERY field `F` admitting zero-sum distinct tuples `t i : Fin (b i + 1) → F`,
the polarized monomial `D_{1, b₀, ..., b_{k-1}}` has symmetric/Waring rank `≤ ∏_i (b_i + 1)`. -/
theorem monomial_waring_ub_zero_sum {k : Nat} (b : Fin k → Nat)
    (t : (i : Fin k) → Fin (b i + 1) → F)
    (hdist : ∀ (i : Fin k) (j1 j2 : Fin (b i + 1)), j1 ≠ j2 → t i j1 ≠ t i j2)
    (hsum : ∀ i : Fin k, finSum (b i + 1) (t i) = 0) :
    HasSymRank (monomialTensor (F := F) (d := 1 + finSumNat k b) (consExp 1 b))
      (finProdNat k (fun i => b i + 1)) := by
  refine ⟨prodWeight k b t, prodVec k b t, fun idx => ?_⟩
  -- Rewrite each `symPower` via `symPower_eq_prod_pow`, peel off coordinate `0` (`prodVec ... 0 = 1`)!
  have hrhs : finSum (finProdNat k (fun i => b i + 1))
      (fun r => prodWeight k b t r * symPower (d := 1 + finSumNat k b) (prodVec k b t r) idx) =
      finProd k (fun i => divDiff (b i) (t i) (fun x => Field.pow x (countVal idx i.succ))) := by
    rw [← prodSum_factor k b t (fun i => countVal idx i.succ)]
    apply finSum_congr; intro r
    rw [symPower_eq_prod_pow, finProd_succ_first, prodVec_zero, Field.pow_one_base, Field.one_mul]
  rw [hrhs]
  -- Now compare with `monomialTensor (consExp 1 b) idx` using `countVal idx 0 + ∑ countVal idx i.succ = 1 + ∑ b i`!
  have htot : countVal idx ⟨0, Nat.zero_lt_succ k⟩ + finSumNat k (fun i => countVal idx i.succ) =
              1 + finSumNat k b := by
    have hs := countVal_sum idx
    rw [finSumNat_succ_first] at hs
    exact hs
  by_cases hall : ∀ i : Fin k, b i ≤ countVal idx i.succ
  · by_cases h0 : countVal idx ⟨0, Nat.zero_lt_succ k⟩ = 1
    · -- Case 1: `countVal idx 0 = 1` and `∀ i, b i ≤ countVal idx i.succ` ⇒ `∀ i, countVal idx i.succ = b i`!
      have heq_all : ∀ i : Fin k, countVal idx i.succ = b i := by
        intro i
        apply Classical.byContradiction; intro hne
        have hgt : b i + 1 ≤ countVal idx i.succ := by have := hall i; omega
        have hsum_gt : finSumNat k b + 1 ≤ finSumNat k (fun j => countVal idx j.succ) := by
          have hpt : ∀ j : Fin k, b j + (if j = i then 1 else 0) ≤ countVal idx j.succ := by
            intro j; by_cases hj : j = i
            · subst hj; simp; exact hgt
            · simp [hj]; exact hall j
          have hle := finSumNat_le_of_le hpt
          rw [finSumNat_add, finSumNat_ite_eq i (fun _ => 1)] at hle
          exact hle
        omega
      have hmatch : ∀ j : Fin (k + 1), countVal idx j = consExp 1 b j := by
        intro j
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
          rw [hj0, consExp_zero]; exact h0
        · let i : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hji : j = i.succ := Fin.ext (by dsimp [i, Fin.succ]; omega)
          rw [hji, consExp_succ]; exact heq_all i
      rw [(monomialTensor_eq_one_iff (consExp 1 b) idx).mpr hmatch]
      have hones : ∀ i : Fin k, divDiff (b i) (t i) (fun x => Field.pow x (countVal idx i.succ)) = 1 := by
        intro i; rw [heq_all i]; exact divDiff_pow_eq (b i) (t i) (hdist i)
      rw [finProd_congr hones, finProd_const_one]
    · -- Case 2: `∀ i, b i ≤ countVal idx i.succ` and `countVal idx 0 ≠ 1`.
      -- Since `∑ (countVal - b) + countVal 0 = 1`, we MUST have `countVal idx 0 = 0` and SOME `i0` has `countVal idx i0.succ = b i0 + 1`!
      have hsum_le : finSumNat k b ≤ finSumNat k (fun i => countVal idx i.succ) := finSumNat_le_of_le hall
      have h0_zero : countVal idx ⟨0, Nat.zero_lt_succ k⟩ = 0 := by omega
      have hsum_eq : finSumNat k (fun i => countVal idx i.succ) = finSumNat k b + 1 := by omega
      have hex : ∃ i0 : Fin k, countVal idx i0.succ = b i0 + 1 := by
        apply Classical.byContradiction; intro hnone
        have hle_b : ∀ i : Fin k, countVal idx i.succ ≤ b i := by
          intro i
          have hge := hall i
          by_cases hgt : countVal idx i.succ = b i
          · omega
          · by_cases hgt1 : countVal idx i.succ = b i + 1
            · exact absurd ⟨i, hgt1⟩ hnone
            · -- Wait: `countVal idx i.succ ≥ b i + 2` would make `finSumNat ≥ finSumNat k b + 2`, contradicting `hsum_eq`!
              have hge2 : b i + 2 ≤ countVal idx i.succ := by omega
              have hpt : ∀ j : Fin k, b j + (if j = i then 2 else 0) ≤ countVal idx j.succ := by
                intro j; by_cases hj : j = i
                · subst hj; simp; exact hge2
                · simp [hj]; exact hall j
              have h2 := finSumNat_le_of_le hpt
              rw [finSumNat_add, finSumNat_ite_eq i (fun _ => 2)] at h2
              omega
        have hle_sum := finSumNat_le_of_le hle_b
        omega
      obtain ⟨i0, hi0⟩ := hex
      have hzero_lhs : monomialTensor (F := F) (consExp 1 b) idx = 0 := by
        rw [monomialTensor_eq_zero_iff]
        intro hm; have hm0 := hm ⟨0, Nat.zero_lt_succ k⟩
        rw [consExp_zero] at hm0; omega
      rw [hzero_lhs]
      symm
      apply finProd_eq_zero_of_exists (j := i0)
      rw [hi0, divDiff_pow_succ (b i0) (t i0) (hdist i0), hsum i0]
  · -- Case 3: `∃ i0, countVal idx i0.succ < b i0` ⇒ `divDiff ... = 0` AND `monomialTensor = 0`!
    have hex : ∃ i0 : Fin k, countVal idx i0.succ < b i0 := by
      apply Classical.byContradiction; intro hnone
      apply hall; intro i
      exact Classical.byContradiction (fun hlt => hnone ⟨i, by omega⟩)
    obtain ⟨i0, hi0⟩ := hex
    have hzero_lhs : monomialTensor (F := F) (consExp 1 b) idx = 0 := by
      rw [monomialTensor_eq_zero_iff]
      intro hm; have hmi := hm i0.succ
      rw [consExp_succ] at hmi; omega
    rw [hzero_lhs]
    symm
    apply finProd_eq_zero_of_exists (j := i0)
    exact divDiff_pow_lt (countVal idx i0.succ) (b i0) (t i0) (hdist i0) hi0

/-- Explicit rational zero-sum distinct tuple `(1, 2, ..., b, -triSum b)` over `QRat` for every `b ≥ 1`. -/
def triSum (b : Nat) : Nat := finSumNat b (fun j => j.val + 1)

theorem triSum_pos {b : Nat} (hb : 1 ≤ b) : 1 ≤ triSum b := by
  cases b with
  | zero => omega
  | succ b' =>
    unfold triSum
    simp only [finSumNat]
    omega

def qratZeroSumTuple (b : Nat) : Fin (b + 1) → QRat :=
  fun j => if j.val < b then Field.ofNat (j.val + 1) else -(Field.ofNat (triSum b))

theorem qratZeroSumTuple_distinct {b : Nat} (_hb : 1 ≤ b) :
    ∀ j1 j2 : Fin (b + 1), j1 ≠ j2 → qratZeroSumTuple b j1 ≠ qratZeroSumTuple b j2 := by
  intro j1 j2 hne heq
  unfold qratZeroSumTuple at heq
  by_cases h1 : j1.val < b <;> by_cases h2 : j2.val < b
  · simp only [h1, h2, ↓reduceIte] at heq
    have hval : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
    by_cases hlt : j1.val < j2.val
    · have hd : j2.val + 1 = (j1.val + 1) + (j2.val - j1.val) := by omega
      rw [hd, Field.ofNat_add (j1.val + 1)] at heq
      have hz : Field.ofNat (F := QRat) (j2.val - j1.val) = 0 := by
        have := congrArg (fun z => z - Field.ofNat (F := QRat) (j1.val + 1)) heq
        rw [Field.sub_self, Field.add_comm, Field.add_sub_cancel] at this
        exact this.symm
      exact QRat.charZero (j2.val - j1.val) (by omega) hz
    · have hd : j1.val + 1 = (j2.val + 1) + (j1.val - j2.val) := by omega
      rw [hd, Field.ofNat_add (j2.val + 1)] at heq
      have hz : Field.ofNat (F := QRat) (j1.val - j2.val) = 0 := by
        have := congrArg (fun z => z - Field.ofNat (F := QRat) (j2.val + 1)) heq
        rw [Field.sub_self, Field.add_comm, Field.add_sub_cancel] at this
        exact this
      exact QRat.charZero (j1.val - j2.val) (by omega) hz
  · simp only [h1, h2, ↓reduceIte] at heq
    have hz : Field.ofNat (F := QRat) ((j1.val + 1) + triSum b) = 0 := by
      rw [Field.ofNat_add, heq, Field.neg_add_cancel]
    exact QRat.charZero ((j1.val + 1) + triSum b) (by omega) hz
  · simp only [h1, h2, ↓reduceIte] at heq
    have hz : Field.ofNat (F := QRat) ((j2.val + 1) + triSum b) = 0 := by
      rw [Field.ofNat_add, ← heq, Field.neg_add_cancel]
    exact QRat.charZero ((j2.val + 1) + triSum b) (by omega) hz
  · exact hne (Fin.ext (by have := j1.isLt; have := j2.isLt; omega))

theorem qratZeroSumTuple_sum (b : Nat) :
    finSum (b + 1) (qratZeroSumTuple b) = 0 := by
  rw [finSum_succ]
  have hlast : qratZeroSumTuple b ⟨b, Nat.lt_succ_self b⟩ = -(Field.ofNat (triSum b)) := by
    unfold qratZeroSumTuple; simp
  rw [hlast]
  have hpref : finSum b (fun j => qratZeroSumTuple b j.castSucc) = Field.ofNat (triSum b) := by
    unfold triSum
    have hgen : ∀ (m : Nat) (g : Fin m → Nat),
        finSum m (fun j => Field.ofNat (F := QRat) (g j)) = Field.ofNat (finSumNat m g) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro g; rw [finSum_succ, ihm (fun j => g j.castSucc), finSumNat, Field.ofNat_add]
    have hpt : ∀ j : Fin b, qratZeroSumTuple b j.castSucc = Field.ofNat (j.val + 1) := by
      intro j; unfold qratZeroSumTuple Fin.castSucc; simp [j.isLt]
    rw [finSum_congr hpt, hgen]
  rw [hpref, Field.add_neg_cancel]

/-- **Universal Rational (`QRat`) Waring Upper Bound (`monomial_waring_ub_qrat`):**
Over `QRat`, for EVERY `k ≥ 0` and ALL `b : Fin k → Nat` with `∀ i, 1 ≤ b i`,
`D_{1, b₀, ..., b_{k-1}}` has an exact rational symmetric decomposition of length `∏_i (b_i + 1)`. -/
theorem monomial_waring_ub_qrat {k : Nat} (b : Fin k → Nat) (hb : ∀ i, 1 ≤ b i) :
    HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat k b) (consExp 1 b))
      (finProdNat k (fun i => b i + 1)) :=
  monomial_waring_ub_zero_sum b (fun i => qratZeroSumTuple (b i))
    (fun i => qratZeroSumTuple_distinct (hb i))
    (fun i => qratZeroSumTuple_sum (b i))

end ZeroSumUpperBound

/-! ## 5-Line Lower-Unitriangular Unmixed-Support Lower Bound (`monomial_unmixed_rank_lb`) -/

section UnmixedLowerBound

variable {F : Type _} [Field F]

/-- A rank-1 tensor `v` has unmixed `e_p`-support if either all modes vanish at `p` or none do. -/
def UnmixedCoord {d n : Nat} (p : Fin n) (v : Fin d → Fin n → F) : Prop :=
  (∀ s : Fin d, v s p = 0) ∨ (∀ s : Fin d, v s p ≠ 0)

def HasUnmixedRank {d n : Nat} (p : Fin n) (T : Tensor F d n) (R : Nat) : Prop :=
  ∃ v : Fin R → Fin d → Fin n → F,
    (∀ r : Fin R, UnmixedCoord p (v r)) ∧
    ∀ idx : Fin d → Fin n, T idx = finSum R (fun r => pureTensor (v r) idx)

/-- Every symmetric/Waring decomposition of order `d + 1` is automatically unmixed at every coordinate `p`! -/
theorem hasUnmixedRank_of_hasSymRank {d n R : Nat} (p : Fin n) {T : Tensor F (d + 1) n}
    (h : HasSymRank T R) : HasUnmixedRank p T R := by
  obtain ⟨c, v, hT⟩ := h
  letI : DecidablePred (fun r : Fin R => c r = 0) := fun r => Classical.propDecidable _
  refine ⟨fun r s i => if c r = 0 then 0 else if s.val = 0 then c r * v r i else v r i, ?_, ?_⟩
  · intro r
    by_cases hc : c r = 0
    · left; intro s; simp [hc]
    · by_cases hvp : v r p = 0
      · left; intro s; simp only [hc, ↓reduceIte]
        by_cases hs : s.val = 0 <;> simp [hs, hvp, Field.mul_zero]
      · right; intro s; simp only [hc, ↓reduceIte]
        by_cases hs : s.val = 0
        · simp [hs]; exact Field.mul_ne_zero hc hvp
        · simp [hs]; exact hvp
  · intro idx
    rw [hT idx]
    apply finSum_congr; intro r
    by_cases hc : c r = 0
    · rw [hc, Field.zero_mul]
      unfold pureTensor
      symm
      apply finProd_eq_zero_of_exists (j := ⟨0, Nat.zero_lt_succ d⟩)
      simp [hc]
    · unfold pureTensor symPower
      rw [finProd_succ_first, finProd_succ_first]
      dsimp only
      simp only [hc, ↓reduceIte]
      rw [← Field.mul_assoc]
      congr 1

/-- `slice0 p` preserves `HasUnmixedRank p`. -/
theorem slice0_unmixedRank_le {d n R : Nat} (p : Fin n) {T : Tensor F (d + 2) n}
    (h : HasUnmixedRank p T R) : HasUnmixedRank p (slice0 p T) R := by
  obtain ⟨v, hunm, hT⟩ := h
  letI : DecidablePred (fun r : Fin R => v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ p = 0) :=
    fun r => Classical.propDecidable _
  refine ⟨fun r s i =>
      if v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ p = 0 then 0
      else if s.val = 0 then v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ p * v r s.succ i
      else v r s.succ i, ?_, ?_⟩
  · intro r
    by_cases h0 : v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ p = 0
    · left; intro s; dsimp only; simp only [h0, ↓reduceIte]
    · rcases hunm r with hall0 | hallnz
      · exact absurd (hall0 ⟨0, Nat.zero_lt_succ (d + 1)⟩) h0
      · right; intro s; dsimp only; simp only [h0, ↓reduceIte]
        by_cases hs : s.val = 0
        · simp [hs]; exact Field.mul_ne_zero h0 (hallnz s.succ)
        · simp [hs]; exact hallnz s.succ
  · intro idx
    unfold slice0; rw [hT]
    apply finSum_congr; intro r
    by_cases h0 : v r ⟨0, Nat.zero_lt_succ (d + 1)⟩ p = 0
    · unfold pureTensor
      rw [finProd_succ_first, consFin_zero, h0, Field.zero_mul]
      symm
      apply finProd_eq_zero_of_exists (j := ⟨0, Nat.zero_lt_succ d⟩)
      dsimp only; simp only [h0, ↓reduceIte]
    · unfold pureTensor
      rw [finProd_succ_first, consFin_zero, finProd_succ_first, finProd_succ_first]
      dsimp only
      simp only [h0, ↓reduceIte]
      have h0s : consFin p idx (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ = idx ⟨0, Nat.zero_lt_succ d⟩ :=
        consFin_succ p idx _
      rw [h0s, ← Field.mul_assoc]
      congr 1

/-- Decode `idx : Fin (∏_i (b_i + 1))` into an exponent box `α : Fin k → Nat` with `α i ≤ b i`. -/
def decodeBox : (k : Nat) → (b : Fin k → Nat) → Fin (finProdNat k (fun i => b i + 1)) → Fin k → Nat
  | 0, _, _, i => Fin.elim0 i
  | k + 1, b, r, i =>
    let p := finToProd (finProdNat k (fun j => b j.castSucc + 1)) (b ⟨k, Nat.lt_succ_self k⟩ + 1) r
    if h : i.val < k then
      decodeBox k (fun j => b j.castSucc) p.1 ⟨i.val, h⟩
    else
      p.2.val

theorem decodeBox_le : ∀ (k : Nat) (b : Fin k → Nat) (r : Fin (finProdNat k (fun i => b i + 1))) (i : Fin k),
    decodeBox k b r i ≤ b i := by
  intro k
  induction k with
  | zero => intro _ _ i; exact Fin.elim0 i
  | succ k ih =>
    intro b r i
    simp only [decodeBox]
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]
      exact ih (fun j => b j.castSucc) _ ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hi]
      have hlt := (finToProd (finProdNat k (fun j => b j.castSucc + 1)) (b ⟨k, Nat.lt_succ_self k⟩ + 1) r).2.isLt
      omega

theorem decodeBox_inj : ∀ (k : Nat) (b : Fin k → Nat) (r1 r2 : Fin (finProdNat k (fun i => b i + 1))),
    (∀ i, decodeBox k b r1 i = decodeBox k b r2 i) → r1 = r2 := by
  intro k
  induction k with
  | zero =>
    intro _ r1 r2 _
    exact Fin.ext (by have := r1.isLt; have := r2.isLt; simp [finProdNat] at *; omega)
  | succ k ih =>
    intro b r1 r2 heq
    let M := finProdNat k (fun j => b j.castSucc + 1)
    let N := b ⟨k, Nat.lt_succ_self k⟩ + 1
    let p1 := finToProd M N r1
    let p2 := finToProd M N r2
    have h1 : p1.1 = p2.1 := by
      apply ih (fun j => b j.castSucc) p1.1 p2.1
      intro j
      have hj := heq j.castSucc
      simp only [decodeBox] at hj
      have hjlt : j.castSucc.val < k := j.isLt
      simp only [hjlt, ↓reduceDIte] at hj
      exact hj
    have h2 : p1.2 = p2.2 := by
      apply Fin.ext
      have hk := heq ⟨k, Nat.lt_succ_self k⟩
      simp only [decodeBox, Nat.lt_irrefl, ↓reduceDIte] at hk
      exact hk
    have hp : p1 = p2 := Prod.ext h1 h2
    have hpr := congrArg (prodToFin M N) hp
    dsimp only [p1, p2] at hpr
    rw [prodToFin_finToProd M N r1, prodToFin_finToProd M N r2] at hpr
    exact hpr

/-- Build a mode tuple `Fin (finSumNat k c) → Fin k` with exact multiplicity `c i` for each `i : Fin k`. -/
def fillModes : (k : Nat) → (c : Fin k → Nat) → Fin (finSumNat k c) → Fin k
  | 0, _, s => Fin.elim0 s
  | k + 1, c, s =>
    if h : s.val < finSumNat k (fun i => c i.castSucc) then
      (fillModes k (fun i => c i.castSucc) ⟨s.val, h⟩).castSucc
    else
      ⟨k, Nat.lt_succ_self k⟩

theorem countVal_fillModes : ∀ (k : Nat) (c : Fin k → Nat) (i : Fin k),
    countVal (fillModes k c) i = c i := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro c i
    let m1 := finSumNat k (fun j => c j.castSucc)
    let m2 := c ⟨k, Nat.lt_succ_self k⟩
    -- Prove by induction on `m2`? Even simpler: use `countVal_eq_cardFin` + split at `m1`!
    have hsplit_card : ∀ (a b : Nat) (P : Fin (a + b) → Prop),
        cardFin (a + b) P =
          cardFin a (fun s => P ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right a b)⟩) +
          cardFin b (fun s => P ⟨a + s.val, Nat.add_lt_add_left s.isLt a⟩) := by
      intro a b; induction b with
      | zero =>
        intro P
        have hz : cardFin 0 (fun s => P ⟨a + s.val, Nat.add_lt_add_left s.isLt a⟩) = 0 := cardFin_zero _
        rw [hz, Nat.add_zero (cardFin a _)]; apply cardFin_congr; intro s; rfl
      | succ b ihb =>
        intro P
        have h1 : cardFin (a + (b + 1)) P =
                  cardFin (a + b) (fun s => P s.castSucc) +
                  @ite Nat (P ⟨a + b, Nat.lt_succ_self (a + b)⟩) (Classical.propDecidable _) 1 0 := rfl
        rw [h1, ihb (fun s => P s.castSucc), cardFin_succ, Nat.add_assoc]
        rfl
    rw [countVal_eq_cardFin]
    change cardFin (m1 + m2) (fun s => fillModes (k + 1) c s = i) = c i
    rw [hsplit_card m1 m2]
    have hleft : cardFin m1 (fun s => fillModes (k + 1) c ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ = i) =
        if h : i.val < k then c ⟨i.val, by omega⟩ else 0 := by
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        have hcongr : ∀ s : Fin m1,
            (fillModes (k + 1) c ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ = i) ↔
            (fillModes k (fun j => c j.castSucc) s = ⟨i.val, hi⟩) := by
          intro s
          have hfm : fillModes (k + 1) c ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ =
                     (fillModes k (fun j => c j.castSucc) s).castSucc := by
            rw [fillModes]
            have hs : (⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ : Fin (m1 + m2)).val <
                      finSumNat k (fun j => c j.castSucc) := s.isLt
            simp only [hs, ↓reduceDIte]; rfl
          rw [hfm]
          constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
        rw [cardFin_congr hcongr, ← countVal_eq_cardFin, ih (fun j => c j.castSucc) ⟨i.val, hi⟩]
        rfl
      · simp only [hi, ↓reduceDIte]
        have hfalse : ∀ s : Fin m1,
            (fillModes (k + 1) c ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ = i) ↔ False := by
          intro s
          have hfm : fillModes (k + 1) c ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ =
                     (fillModes k (fun j => c j.castSucc) s).castSucc := by
            rw [fillModes]
            have hs : (⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right m1 m2)⟩ : Fin (m1 + m2)).val <
                      finSumNat k (fun j => c j.castSucc) := s.isLt
            simp only [hs, ↓reduceDIte]; rfl
          rw [hfm]
          constructor
          · intro h; have hv := congrArg Fin.val h; dsimp [Fin.castSucc] at hv
            have hlt := (fillModes k (fun j => c j.castSucc) s).isLt; omega
          · intro h; exact False.elim h
        rw [cardFin_congr hfalse, cardFin_false]
    have hright : cardFin m2 (fun s => fillModes (k + 1) c ⟨m1 + s.val, Nat.add_lt_add_left s.isLt m1⟩ = i) =
        if i.val < k then 0 else m2 := by
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceIte]
        have hfalse : ∀ s : Fin m2,
            (fillModes (k + 1) c ⟨m1 + s.val, Nat.add_lt_add_left s.isLt m1⟩ = i) ↔ False := by
          intro s
          have hfm : fillModes (k + 1) c ⟨m1 + s.val, Nat.add_lt_add_left s.isLt m1⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
            unfold fillModes
            have hnot : ¬ (m1 + s.val < finSumNat k (fun j => c j.castSucc)) := by dsimp [m1]; omega
            simp only [hnot, ↓reduceDIte]
          rw [hfm]
          constructor
          · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · intro h; exact False.elim h
        rw [cardFin_congr hfalse, cardFin_false]
      · simp only [hi, ↓reduceIte]
        have htrue : ∀ s : Fin m2,
            (fillModes (k + 1) c ⟨m1 + s.val, Nat.add_lt_add_left s.isLt m1⟩ = i) ↔ True := by
          intro s
          have hfm : fillModes (k + 1) c ⟨m1 + s.val, Nat.add_lt_add_left s.isLt m1⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
            unfold fillModes
            have hnot : ¬ (m1 + s.val < finSumNat k (fun j => c j.castSucc)) := by dsimp [m1]; omega
            simp only [hnot, ↓reduceDIte]
          rw [hfm]
          exact ⟨fun _ => trivial, fun _ => Fin.ext (by dsimp; have := i.isLt; omega)⟩
        rw [cardFin_congr htrue, cardFin_true]
    refine Eq.trans (Eq.trans (congrArg (fun x => x + _) hleft) (congrArg (_ + ·) hright)) ?_
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Nat.zero_add]
      have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [this]

/-- **5-Line Lower-Unitriangular Unmixed-Support Bound (`monomial_unmixed_rank_lb`):**
Over EVERY field `F` (arbitrary characteristic), any decomposition of `D_{1, b₀, ..., b_{k-1}}`
whose terms have unmixed `e_0`-support has length `R ≥ ∏_i (b_i + 1)`. -/
theorem monomial_unmixed_rank_lb {k R : Nat} (b : Fin k → Nat)
    (h : HasUnmixedRank (F := F) ⟨0, Nat.zero_lt_succ k⟩
      (monomialTensor (d := finSumNat k b + 1) (consExp 1 b)) R) :
    finProdNat k (fun i => b i + 1) ≤ R := by
  obtain ⟨v, hunm, hT⟩ := h
  let m := finSumNat k b
  let N := finProdNat k (fun i => b i + 1)
  let box : Fin N → Fin k → Nat := decodeBox k b
  let deg : Fin N → Nat := fun α => finSumNat k (box α)
  have hdeg_le : ∀ α : Fin N, deg α ≤ m := fun α => finSumNat_le_of_le (decodeBox_le k b α)
  -- `p_α : Fin (deg α) → Fin (k + 1)` and `q_β : Fin (m - deg β) → Fin (k + 1)`
  let compBox : Fin N → Fin k → Nat := fun β i => b i - box β i
  have hcomp_sum : ∀ β : Fin N, finSumNat k (compBox β) = m - deg β := by
    intro β
    have hadd : finSumNat k (box β) + finSumNat k (compBox β) = finSumNat k b := by
      rw [← finSumNat_add]
      apply finSumNat_congr; intro i
      have hle := decodeBox_le k b β i; dsimp only [box, compBox]; omega
    have := hdeg_le β; dsimp [deg, m] at *; omega
  -- Normalize unmixed terms at `p = 0`:
  letI : DecidablePred (fun r : Fin R => v r ⟨m, Nat.lt_succ_self m⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0) :=
    fun r => Classical.propDecidable _
  let lam : Fin R → F := fun r => finProd (m + 1) (fun s => v r s ⟨0, Nat.zero_lt_succ k⟩)
  let w : Fin R → Fin (m + 1) → Fin (k + 1) → F := fun r s i =>
    Field.inv (v r s ⟨0, Nat.zero_lt_succ k⟩) * v r s i
  let L : Fin N → Fin R → F := fun α r =>
    if v r ⟨m, Nat.lt_succ_self m⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0 then 0
    else lam r * finProd (deg α) (fun s =>
      w r ⟨s.val, by have := s.isLt; have := hdeg_le α; omega⟩ ((fillModes k (box α) s).succ))
  let Rmat : Fin R → Fin N → F := fun r β =>
    if v r ⟨m, Nat.lt_succ_self m⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0 then 0
    else finProd (finSumNat k (compBox β)) (fun s =>
      w r ⟨deg β + s.val, by have := s.isLt; have := hcomp_sum β; have := hdeg_le β; omega⟩
        ((fillModes k (compBox β) s).succ))
  let G : Fin N → Fin N → F := fun α β => finSum R (fun r => L α r * Rmat r β)
  -- Key claim: whenever `deg α ≤ deg β`, `G α β = if α = β then 1 else 0`!
  have hG_upper : ∀ α β : Fin N, deg α ≤ deg β → G α β = if α = β then 1 else 0 := by
    intro α β hle
    -- Construct the exact mode tuple `idx_{α, β} : Fin (m + 1) → Fin (k + 1)`!
    let idx : Fin (m + 1) → Fin (k + 1) := fun s =>
      if h1 : s.val < deg α then
        (fillModes k (box α) ⟨s.val, h1⟩).succ
      else if h2 : s.val < deg β then
        ⟨0, Nat.zero_lt_succ k⟩
      else if h3 : s.val < m then
        (fillModes k (compBox β) ⟨s.val - deg β, by have := hcomp_sum β; omega⟩).succ
      else
        ⟨0, Nat.zero_lt_succ k⟩
    -- Step 1: Show `L α r * Rmat r β = pureTensor (v r) idx` for EVERY `r`!
    have hterm : ∀ r : Fin R, L α r * Rmat r β = pureTensor (v r) idx := by
      intro r
      by_cases h0 : v r ⟨m, Nat.lt_succ_self m⟩ ⟨0, Nat.zero_lt_succ k⟩ = 0
      · dsimp only [L, Rmat]; simp only [h0, ↓reduceIte, Field.zero_mul]
        unfold pureTensor; symm
        apply finProd_eq_zero_of_exists (j := ⟨m, Nat.lt_succ_self m⟩)
        have hidxm : idx ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ k⟩ := by
          dsimp only [idx]
          have h1 : ¬ (m < deg α) := by have := hdeg_le α; omega
          have h2 : ¬ (m < deg β) := by have := hdeg_le β; omega
          have h3 : ¬ (m < m) := Nat.lt_irrefl m
          simp [h1, h2, h3]
        rw [hidxm]; exact h0
      · rcases hunm r with hall0 | hallnz
        · exact absurd (hall0 ⟨m, Nat.lt_succ_self m⟩) h0
        · dsimp only [L, Rmat]; simp only [h0, ↓reduceIte]
          -- Notice `pureTensor (v r) idx = lam r * finProd (m + 1) (fun s => w r s (idx s))`!
          have hnorm : pureTensor (v r) idx = lam r * finProd (m + 1) (fun s => w r s (idx s)) := by
            unfold pureTensor; dsimp only [lam, w]
            rw [← finProd_mul]
            apply finProd_congr; intro s
            rw [← Field.mul_assoc, Field.mul_inv_cancel _ (hallnz s), Field.one_mul]
          rw [hnorm, Field.mul_assoc]
          congr 1
          -- Split `finProd (m + 1)` into `[0..deg α) * [deg α..deg β) * [deg β..m) * {m}`!
          have hw0 : ∀ s : Fin (m + 1), w r s ⟨0, Nat.zero_lt_succ k⟩ = 1 := by
            intro s; dsimp only [w]; exact Field.inv_mul_cancel (hallnz s)
          rw [finProd_succ]
          have hlast1 : w r ⟨m, Nat.lt_succ_self m⟩ (idx ⟨m, Nat.lt_succ_self m⟩) = 1 := by
            have hidxm : idx ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ k⟩ := by
              dsimp only [idx]
              have h1 : ¬ (m < deg α) := by have := hdeg_le α; omega
              have h2 : ¬ (m < deg β) := by have := hdeg_le β; omega
              have h3 : ¬ (m < m) := Nat.lt_irrefl m
              simp [h1, h2, h3]
            rw [hidxm, hw0]
          rw [hlast1, Field.mul_one]
          -- Helper cast lemmas for `finProd` and `cardFin` across equal lengths
          have hfinProd_cast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (f1 : Fin n1 → F) (f2 : Fin n2 → F),
              (∀ s : Fin n1, f1 s = f2 ⟨s.val, hn ▸ s.isLt⟩) → finProd n1 f1 = finProd n2 f2 := by
            intro n1 n2 hn; subst hn; intro f1 f2 hf; exact finProd_congr hf
          -- Split `[0..m)` into `[0..deg β)` and `[deg β..m)` using `finProd_add_split`!
          let cLen := finSumNat k (compBox β)
          have hm_eq : m = deg β + cLen := by have := hcomp_sum β; have := hdeg_le β; omega
          have hsplit1 : finProd m (fun s => w r s.castSucc (idx s.castSucc)) =
              finProd (deg β) (fun s => w r ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩
                (idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩)) *
              finProd cLen (fun s => w r ⟨deg β + s.val, by have := s.isLt; omega⟩
                (idx ⟨deg β + s.val, by have := s.isLt; omega⟩)) := by
            have := finProd_add_split (deg β) cLen (fun s => w r ⟨s.val, by have := s.isLt; omega⟩ (idx ⟨s.val, by have := s.isLt; omega⟩))
            have hcast : finProd m (fun s => w r s.castSucc (idx s.castSucc)) =
                         finProd (deg β + cLen) (fun s => w r ⟨s.val, by have := s.isLt; omega⟩ (idx ⟨s.val, by have := s.isLt; omega⟩)) :=
              hfinProd_cast m (deg β + cLen) hm_eq _ _ (fun _ => rfl)
            rw [hcast, this]
          rw [hsplit1]
          -- Split `[0..deg β)` into `[0..deg α)` and `[deg α..deg β)` (where `idx = 0`, so `w = 1`!)
          let mid := deg β - deg α
          have hdb_eq : deg β = deg α + mid := by omega
          have hsplit2 : finProd (deg β) (fun s => w r ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩
                (idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩)) =
              finProd (deg α) (fun s => w r ⟨s.val, by have := s.isLt; have := hdeg_le α; omega⟩
                ((fillModes k (box α) s).succ)) := by
            have hcast : finProd (deg β) (fun s => w r ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩
                  (idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩)) =
                finProd (deg α + mid) (fun s => w r ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩
                  (idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩)) :=
              hfinProd_cast (deg β) (deg α + mid) hdb_eq _ _ (fun _ => rfl)
            rw [hcast, finProd_add_split]
            have hmid : finProd mid (fun s => w r ⟨deg α + s.val, by have := s.isLt; have := hdeg_le β; omega⟩
                  (idx ⟨deg α + s.val, by have := s.isLt; have := hdeg_le β; omega⟩)) = 1 := by
              rw [finProd_congr (g := fun _ => (1 : F)), finProd_const_one]
              intro s
              have hidx0 : idx ⟨deg α + s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩ := by
                dsimp only [idx]
                have h1 : ¬ (deg α + s.val < deg α) := by omega
                have h2 : deg α + s.val < deg β := by have := s.isLt; omega
                simp [h1, h2]
              rw [hidx0, hw0]
            rw [hmid, Field.mul_one]
            apply finProd_congr; intro s
            have hidx_a : idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = (fillModes k (box α) s).succ := by
              dsimp only [idx]; simp [s.isLt]
            rw [hidx_a]
          rw [hsplit2]
          congr 1
          apply finProd_congr; intro s
          have hidx_b : idx ⟨deg β + s.val, by have := s.isLt; omega⟩ = (fillModes k (compBox β) s).succ := by
            dsimp only [idx]
            have h1 : ¬ (deg β + s.val < deg α) := by omega
            have h2 : ¬ (deg β + s.val < deg β) := by omega
            have h3 : deg β + s.val < m := by have := s.isLt; omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 2; apply Fin.ext; dsimp; omega
          rw [hidx_b]
    -- Step 2: Therefore `G α β = D_{1, b}(idx)`!
    have hG_eq : G α β = monomialTensor (F := F) (d := m + 1) (consExp 1 b) idx := by
      dsimp only [G]; rw [finSum_congr hterm, ← hT idx]
    rw [hG_eq]
    -- Step 3: Evaluate `countVal idx 0` and `countVal idx i.succ`!
    have hcard_cast : ∀ (n1 n2 : Nat) (hn : n1 = n2) (P1 : Fin n1 → Prop) (P2 : Fin n2 → Prop),
        (∀ s : Fin n1, P1 s ↔ P2 ⟨s.val, hn ▸ s.isLt⟩) → cardFin n1 P1 = cardFin n2 P2 := by
      intro n1 n2 hn; subst hn; intro P1 P2 hP; exact cardFin_congr hP
    have hsplit_card : ∀ (a b : Nat) (P : Fin (a + b) → Prop),
        cardFin (a + b) P =
          cardFin a (fun s => P ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right a b)⟩) +
          cardFin b (fun s => P ⟨a + s.val, Nat.add_lt_add_left s.isLt a⟩) := by
      intro a b; induction b with
      | zero =>
        intro P
        have hz : cardFin 0 (fun s => P ⟨a + s.val, Nat.add_lt_add_left s.isLt a⟩) = 0 := cardFin_zero _
        rw [hz, Nat.add_zero (cardFin a _)]; apply cardFin_congr; intro s; rfl
      | succ b ihb =>
        intro P
        have h1 : cardFin (a + (b + 1)) P =
                  cardFin (a + b) (fun s => P s.castSucc) +
                  @ite Nat (P ⟨a + b, Nat.lt_succ_self (a + b)⟩) (Classical.propDecidable _) 1 0 := rfl
        rw [h1, ihb (fun s => P s.castSucc), cardFin_succ, Nat.add_assoc]
        rfl
    -- Compute `countVal idx 0 = (deg β - deg α) + 1`:
    have hcnt0 : countVal idx ⟨0, Nat.zero_lt_succ k⟩ = (deg β - deg α) + 1 := by
      rw [countVal_eq_cardFin, cardFin_succ]
      have hlast0 : idx ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ k⟩ := by
        dsimp only [idx]
        have h1 : ¬ (m < deg α) := by have := hdeg_le α; omega
        have h2 : ¬ (m < deg β) := by have := hdeg_le β; omega
        have h3 : ¬ (m < m) := Nat.lt_irrefl m
        simp [h1, h2, h3]
      simp only [hlast0, ↓reduceIte]
      let cLen := finSumNat k (compBox β)
      have hm_eq : m = deg β + cLen := by have := hcomp_sum β; have := hdeg_le β; omega
      have h1 : cardFin m (fun s => idx s.castSucc = ⟨0, Nat.zero_lt_succ k⟩) =
                cardFin (deg β + cLen) (fun s => idx ⟨s.val, by have := s.isLt; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) :=
        hcard_cast m (deg β + cLen) hm_eq _ _ (fun _ => Iff.rfl)
      rw [h1, hsplit_card (deg β) cLen]
      have htail0 : cardFin cLen (fun s => idx ⟨deg β + s.val, by have := s.isLt; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) = 0 := by
        rw [cardFin_congr (Q := fun _ => False), cardFin_false]
        intro s; constructor
        · intro heq; dsimp only [idx] at heq
          have ha : ¬ (deg β + s.val < deg α) := by omega
          have hb : ¬ (deg β + s.val < deg β) := by omega
          have hc : deg β + s.val < m := by have := s.isLt; omega
          simp only [ha, hb, hc, ↓reduceDIte] at heq
          have hv := congrArg Fin.val heq; dsimp [Fin.succ] at hv; omega
        · intro hf; exact False.elim hf
      rw [htail0, Nat.add_zero]
      let mid := deg β - deg α
      have hdb_eq : deg β = deg α + mid := by omega
      have h2 : cardFin (deg β) (fun s => idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) =
                cardFin (deg α + mid) (fun s => idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) :=
        hcard_cast (deg β) (deg α + mid) hdb_eq _ _ (fun _ => Iff.rfl)
      rw [h2, hsplit_card (deg α) mid]
      have hhead0 : cardFin (deg α) (fun s => idx ⟨s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) = 0 := by
        rw [cardFin_congr (Q := fun _ => False), cardFin_false]
        intro s; constructor
        · intro heq; dsimp only [idx] at heq; simp only [s.isLt, ↓reduceDIte] at heq
          have hv := congrArg Fin.val heq; dsimp [Fin.succ] at hv; omega
        · intro hf; exact False.elim hf
      have hmid0 : cardFin mid (fun s => idx ⟨deg α + s.val, by have := s.isLt; have := hdeg_le β; omega⟩ = ⟨0, Nat.zero_lt_succ k⟩) = mid := by
        rw [cardFin_congr (Q := fun _ => True), cardFin_true]
        intro s; constructor
        · intro _; trivial
        · intro _; dsimp only [idx]
          have ha : ¬ (deg α + s.val < deg α) := by omega
          have hb : deg α + s.val < deg β := by have := s.isLt; omega
          simp [ha, hb]
      rw [hhead0, hmid0, Nat.zero_add]
    by_cases hlt : deg α < deg β
    · -- `deg α < deg β` ⇒ `α ≠ β` AND `countVal idx 0 ≥ 2 ≠ 1` ⇒ `0`!
      have hne : α ≠ β := fun h => by subst h; omega
      simp only [hne, ↓reduceIte]
      rw [monomialTensor_eq_zero_iff]
      intro hm; have hm0 := hm ⟨0, Nat.zero_lt_succ k⟩; rw [consExp_zero] at hm0; omega
    · -- `deg α = deg β`! Compute `countVal idx i.succ = box α i + (b i - box β i)`!
      have hdeq : deg α = deg β := by omega
      have hcnti : ∀ i : Fin k, countVal idx i.succ = box α i + compBox β i := by
        intro i
        rw [countVal_eq_cardFin, cardFin_succ]
        have hlast_ne : idx ⟨m, Nat.lt_succ_self m⟩ ≠ i.succ := by
          dsimp only [idx]
          have h1 : ¬ (m < deg α) := by have := hdeg_le α; omega
          have h2 : ¬ (m < deg β) := by have := hdeg_le β; omega
          have h3 : ¬ (m < m) := Nat.lt_irrefl m
          simp only [h1, h2, h3, ↓reduceDIte]
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.succ] at hv; omega
        simp only [hlast_ne, ↓reduceIte, Nat.add_zero]
        let cLen := finSumNat k (compBox β)
        have hm_eq : m = deg β + cLen := by have := hcomp_sum β; have := hdeg_le β; omega
        have h1 : cardFin m (fun s => idx s.castSucc = i.succ) =
                  cardFin (deg β + cLen) (fun s => idx ⟨s.val, by have := s.isLt; omega⟩ = i.succ) :=
          hcard_cast m (deg β + cLen) hm_eq _ _ (fun _ => Iff.rfl)
        rw [h1, hsplit_card (deg β) cLen]
        have hleft : cardFin (deg β) (fun s => idx ⟨s.val, by have := s.isLt; omega⟩ = i.succ) = box α i := by
          have hc : cardFin (deg β) (fun s => idx ⟨s.val, by have := s.isLt; omega⟩ = i.succ) =
                    cardFin (deg α) (fun s => idx ⟨s.val, by have := s.isLt; omega⟩ = i.succ) :=
            hcard_cast (deg β) (deg α) hdeq.symm _ _ (fun _ => Iff.rfl)
          rw [hc]
          have hcongr : ∀ s : Fin (deg α),
              (idx ⟨s.val, by have := s.isLt; omega⟩ = i.succ) ↔ (fillModes k (box α) s = i) := by
            intro s; dsimp only [idx]; simp only [s.isLt, ↓reduceDIte]
            constructor <;> intro h
            · exact Fin.ext (by have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega)
            · rw [h]
          rw [cardFin_congr hcongr, ← countVal_eq_cardFin, countVal_fillModes]
        have hright : cardFin cLen (fun s => idx ⟨deg β + s.val, by have := s.isLt; omega⟩ = i.succ) = compBox β i := by
          have hcongr : ∀ s : Fin cLen,
              (idx ⟨deg β + s.val, by have := s.isLt; omega⟩ = i.succ) ↔ (fillModes k (compBox β) s = i) := by
            intro s; dsimp only [idx]
            have ha : ¬ (deg β + s.val < deg α) := by omega
            have hb : ¬ (deg β + s.val < deg β) := by omega
            have hc : deg β + s.val < m := by have := s.isLt; omega
            simp only [ha, hb, hc, ↓reduceDIte]
            have hs_eq : (⟨deg β + s.val - deg β, by have := hcomp_sum β; omega⟩ : Fin cLen) = s :=
              Fin.ext (by dsimp; omega)
            rw [hs_eq]
            constructor <;> intro h
            · exact Fin.ext (by have := congrArg Fin.val h; dsimp [Fin.succ] at this; omega)
            · rw [h]
          rw [cardFin_congr hcongr, ← countVal_eq_cardFin, countVal_fillModes]
        rw [hleft, hright]
      by_cases hab : α = β
      · subst hab; simp only [↓reduceIte]
        rw [monomialTensor_eq_one_iff]
        intro j
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
          rw [hj0, consExp_zero, hcnt0]; omega
        · let i : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hji : j = i.succ := Fin.ext (by dsimp [i, Fin.succ]; omega)
          rw [hji, consExp_succ, hcnti i]
          have hle_i := decodeBox_le k b α i; dsimp only [box, compBox]; omega
      · simp only [hab, ↓reduceIte]
        rw [monomialTensor_eq_zero_iff]
        intro hm
        apply hab
        apply decodeBox_inj k b α β
        intro i
        have hmi := hm i.succ
        rw [consExp_succ, hcnti i] at hmi
        have hle_b := decodeBox_le k b β i
        dsimp [box, compBox] at hmi ⊢
        omega
  -- Step 4: `G` is injective by strong induction on `deg α`!
  have hG_inj : ∀ x : Fin N → F, (∀ α : Fin N, finSum N (fun β => G α β * x β) = 0) → ∀ β, x β = 0 := by
    intro x hGx
    -- Strong induction on `d : Nat`: `∀ β, deg β < d → x β = 0`!
    have hind : ∀ d : Nat, ∀ β : Fin N, deg β < d → x β = 0 := by
      intro d
      induction d with
      | zero => intro β hlt; omega
      | succ d ih =>
        intro α hlt
        by_cases hlt' : deg α < d
        · exact ih α hlt'
        · have hda : deg α = d := by omega
          have hrow := hGx α
          -- Split `∑_β G α β * x β` into `β = α` (`1 * x α`) and `β ≠ α` (`0`!)
          have hpt : ∀ β : Fin N, G α β * x β = if β = α then x α else 0 := by
            intro β
            by_cases hba : β = α
            · rw [hba, hG_upper α α (Nat.le_refl _)]; simp [Field.one_mul]
            · simp only [hba, ↓reduceIte]
              by_cases hle : deg α ≤ deg β
              · rw [hG_upper α β hle]
                have hab : α ≠ β := Ne.symm hba
                simp [hab, Field.zero_mul]
              · have hlt_b : deg β < d := by omega
                rw [ih β hlt_b, Field.mul_zero]
          rw [finSum_congr hpt, finSum_ite_eq N α (fun _ => x α)] at hrow
          exact hrow
    intro β
    exact hind (deg β + 1) β (Nat.lt_succ_self _)
  -- Step 5: `G = L * Rmat` factors through `F^R`, so `N ≤ R`!
  exact mat_factor_rank_lb G L Rmat (fun _ _ => rfl) hG_inj

/-- **Universal Arbitrary-Field Symmetric/Waring Rank Lower Bound (`monomial_sym_rank_lb`):**
Over EVERY field `F` (including `GF2`, `GF3`, `GF5`, `QRat`), for ALL `k` and ALL `b : Fin k → Nat`,
`HasSymRank D_{1, b₀, ..., b_{k-1}} R → ∏_i (b_i + 1) ≤ R`. -/
theorem monomial_sym_rank_lb {k R : Nat} (b : Fin k → Nat)
    (h : HasSymRank (monomialTensor (F := F) (d := 1 + finSumNat k b) (consExp 1 b)) R) :
    finProdNat k (fun i => b i + 1) ≤ R := by
  have hcast : 1 + finSumNat k b = finSumNat k b + 1 := Nat.add_comm 1 _
  have hunm := hasUnmixedRank_of_hasSymRank (p := ⟨0, Nat.zero_lt_succ k⟩)
    (by rw [hcast] at h; exact h)
  exact monomial_unmixed_rank_lb b hunm

/-- **Exact Rational Waring Rank of All `a₀ = 1` Monomials (`monomial_sym_rank_exact_qrat`):**
Over `QRat`, for EVERY `k` and ALL `b : Fin k → Nat` (`∀ i, 1 ≤ b i`),
`D_{1, b₀, ..., b_{k-1}}` has exact Waring rank `∏_i (b_i + 1)`. -/
theorem monomial_sym_rank_exact_qrat {k : Nat} (b : Fin k → Nat) (hb : ∀ i, 1 ≤ b i) :
    HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat k b) (consExp 1 b))
      (finProdNat k (fun i => b i + 1)) ∧
    ∀ R, HasSymRank (monomialTensor (F := QRat) (d := 1 + finSumNat k b) (consExp 1 b)) R →
      finProdNat k (fun i => b i + 1) ≤ R :=
  ⟨monomial_waring_ub_qrat b hb, fun _ h => monomial_sym_rank_lb b h⟩

end UnmixedLowerBound

end MonomialRank
