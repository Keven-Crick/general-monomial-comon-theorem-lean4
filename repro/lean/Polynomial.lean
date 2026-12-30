import Numbers
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

def totalN (n : Nat) : (k : Nat) → (Wd n k → Nat) → Nat
| 0,f => f (fun i => Fin.elim0 i)
| k+1,f => finSumNat n (fun j => totalN n k (fun t => f (consFin j t)))
def total (n : Nat) : (k : Nat) → Tensor F k n → F
| 0,f => f (fun i => Fin.elim0 i)
| k+1,f => finSum n (fun j => total n k (slice0 j f))
def hit (a : Hist n) (w : Wd n k) := if ∀ i, countVal w i = a i then 1 else (0:Nat)
def mult (k : Nat) (a : Hist n) := totalN n k (hit a)
def den (a : Hist n) := finProdNat n (fun j => fact (a j))
theorem times (f : Hist n) (s : Nat) :
    finSumNat n f * s = finSumNat n (fun j => f j * s) := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih => simp only [finSumNat,Nat.add_mul,ih]
theorem change_one (f g : Hist n) (i : Fin n) (s : Nat)
    (h : f i = s * g i) (off : ∀ j, j ≠ i → f j = g j) :
    finProdNat n f = s * finProdNat n g := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let j : Fin (n+1) := ⟨n,by omega⟩
    rw [finProdNat,finProdNat]
    by_cases e : i=j
    · rw [e] at h off
      have eq : (fun t : Fin n => f t.castSucc) = (fun t : Fin n => g t.castSucc) :=
        funext (fun t => off _ (by intro q;have z := congrArg Fin.val q;change t.val = n at z;omega))
      unfold j at h;rw [eq,h,Nat.mul_left_comm]
    have ne : i.val < n := by
      have z : i.val ≠ n := fun q => e (Fin.ext q)
      omega
    rw [ih (fun t => f t.castSucc) (fun t => g t.castSucc) ⟨i.val,ne⟩ h
      (fun t q => off _ (fun z => q (Fin.ext (congrArg (fun a : Fin (n+1) => a.val) z)))),off _ (Ne.symm e),Nat.mul_assoc]
theorem zeroTotal : totalN n k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [totalN,ih,finSumNat_zero]
theorem factorial (a : Hist n) (e : finSumNat n a = k) : mult k a * den a = fact k := by
  induction k generalizing a with
  | zero =>
    have z (i) : a i = 0 := (rigid (a:=a) (b:=fun _ => 0) (fun _ => Nat.zero_le _)
      ((finSumNat_zero _).trans e.symm) i).symm
    have h (m) : finProdNat m (fun _ => 1) = 1 := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [finProdNat,ih,Nat.mul_one]
    simp [mult,totalN,hit,countVal,den,z,fact,h]
  | succ k ih =>
    unfold mult;rw [totalN,times]
    have t : fact (k+1) = finSumNat n (fun j => a j * fact k) := by
      rw [← times,e];rfl
    rw [t];apply finSumNat_congr;intro i
    by_cases u : a i = 0
    · have z (w : Wd n k) : hit a (consFin i w) = 0 := by
        unfold hit;split
        · rename_i h;have := h i;simp [countVal_consFin,u] at this
        · rfl
      simp only [z,u,zeroTotal,Nat.zero_mul]
    have z (w : Wd n k) : hit a (consFin i w) = hit (decExp a i) w := by
      have q (j) : countVal (consFin i w) j = a j ↔ countVal w j = decExp a i j := by
        rw [countVal_consFin];by_cases t : j=i
        · subst j;simp [decExp];omega
        simp [t,Ne.symm t,decExp]
      unfold hit;simp only [q]
    have g (j) : a j = decExp a i j + if j=i then 1 else 0 := by
      by_cases y : j=i <;> simp [decExp,y] <;> omega
    rw [finSumNat_congr g,finSumNat_add,finSumNat_ite_eq i (fun _ => 1)] at e
    have dd : den a = a i * den (decExp a i) := by
      apply change_one _ _ i
      · simp only [decExp,↓reduceIte]
        generalize a i = v at *
        cases v with
        | zero => contradiction
        | succ v => rfl
      · intro j h;simp [decExp,h]
    simp only [z,dd]
    rw [Nat.mul_left_comm,← ih (decExp a i) (by omega)];rfl
theorem castTotal (f : Wd n k → Nat) :
    total n k (fun w => Field.ofNat (F:=F) (f w)) = Field.ofNat (totalN n k f) := by
  have g (m) (b : Hist m) : finSum m (fun j => Field.ofNat (F:=F) (b j)) =
      Field.ofNat (finSumNat m b) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [finSum_succ,finSumNat,ih,Field.ofNat_add]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,totalN,← g];apply finSum_congr;intro i
    exact ih (fun w => f (consFin i w))
def poly (T : Tensor F k n) (b : Hist n) :=
  total n k (fun w => if ∀ j, countVal w j = b j then T w else 0)
theorem diagonal (a b : Hist n) :
    poly (monomialTensor (F:=F) (d:=k) a) b =
      open Classical in if a=b then Field.ofNat (mult k a) else 0 := by
  classical
  have g : total n k (fun _ => (0:F)) = 0 := by
    simpa only [zeroTotal,Field.ofNat_zero] using (castTotal (F:=F) (fun _ : Wd n k => 0))
  unfold poly
  by_cases q : a=b
  · subst b;simp only [↓reduceIte,mult]
    rw [← castTotal];congr 1;funext w
    by_cases t : ∀ j, countVal w j = a j
    · simp [hit,t,(monomialTensor_eq_one_iff _ _).mpr t,Field.ofNat_one]
    simp [hit,t,Field.ofNat_zero]
  simp only [q,↓reduceIte]
  refine Eq.trans ?_ g
  congr 1;funext w;split
  · rename_i h;exact (monomialTensor_eq_zero_iff _ _).mpr
      (fun t => q (funext (fun j => (t j).symm.trans (h j))))
  · rfl

end
end Mix
