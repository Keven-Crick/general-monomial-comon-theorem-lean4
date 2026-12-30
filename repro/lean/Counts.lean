import Polynomial
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

def Lists (a : Hist n) (k m : Nat) :=
  ∃ B : Fin m → Hist n, (∀ i, valid a k (B i)) ∧
    (∀ i j, B i = B j → i=j) ∧ ∀ b, valid a k b → ∃ i, B i=b
theorem boxes (a : Hist n) (k : Nat) : ∃ m, Lists a k m := by
  classical
  obtain ⟨r,e,s,h⟩ := enum n k
  let C := fun i => countVal (e i)
  have pick (b : Hist n) (ok : valid a k b) : ∃ i, C i = b := by
    obtain ⟨w,t⟩ := word ok.1
    obtain ⟨i,rfl⟩ := s w
    exact ⟨i,funext t⟩
  let P := fun i => ∃ p : valid a k (C i), Classical.choose (pick (C i) p) = i
  obtain ⟨f,p,g,z⟩ := cardFin_enum r P
  refine ⟨cardFin r P,fun i => C (f i),fun i => (p i).choose,?_,?_⟩
  · intro i j t
    obtain ⟨pi,ei⟩ := p i
    obtain ⟨pj,ej⟩ := p j
    have eq : ∀ b c, ∀ x : valid a k b, ∀ y : valid a k c, b=c →
        Classical.choose (pick b x) = Classical.choose (pick c y) := by
      intro b c x y a1;subst c;rfl
    exact g i j (ei.symm.trans ((eq _ _ pi pj t).trans ej))
  · intro b ok
    let i := Classical.choose (pick b ok)
    have t : C i = b := Classical.choose_spec (pick b ok)
    have y : P i := by
      unfold P
      rw [t];exact ⟨ok,rfl⟩
    obtain ⟨j,u⟩ := z i y
    exact ⟨j,(congrArg C u).trans t⟩
def h (a : Hist n) (k : Nat) := Classical.choose (boxes a k)
def feasible (F : Type u) [Field F] (a : Hist n) (k r : Nat) :=
  ∃ v : Fin r → Fin k → Fin n → F, Cover a v
theorem exists_cover (F : Type u) [Field F] (a : Hist n) (k : Nat) :
    ∃ r, feasible F a k r := by
  classical
  obtain ⟨r,e,s,i⟩ := enum n k
  refine ⟨r, fun j t y => if y=e j t then 1 else 0,?_⟩
  intro b _
  let T : Tensor F k n := monomialTensor b
  refine ⟨fun j => T (e j),?_⟩
  intro w
  obtain ⟨j,rfl⟩ := s w
  change _ = T (e j)
  rw [← finSum_ite_eq r j (fun u => T (e u))]
  apply finSum_congr;intro u
  by_cases g : u=j
  · subst u;simp only [pureTensor,↓reduceIte,finProd_const_one,Field.mul_one]
  have ne : ∃ t, e j t ≠ e u t := Classical.byContradiction (fun x =>
    g (i u j (funext (fun t => Classical.byContradiction (fun a1 => x ⟨t,Ne.symm a1⟩)))))
  obtain ⟨t,nt⟩ := ne
  have zero : pureTensor (fun t y => if y=e u t then (1:F) else 0) (e j) = 0 :=
    finProd_eq_zero_of_exists (j:=t) (by simp [nt])
  simp only [g,↓reduceIte,zero,Field.mul_zero]
def rk (F : Type u) [Field F] (a : Hist n) (k : Nat) :=
  Classical.choose (minimal _ (exists_cover F a k))
theorem truncation (F : Type u) [Field F] (a : Hist n) (x : Fin n) (pos : 0<a x)
    (size : a x + 1 + k ≤ finSumNat n a) :
    h a (a x + 1 + k) + rk F a k ≤ rk F a (a x + 1 + k) := by
  obtain ⟨B,ok,inj,_⟩ := Classical.choose_spec (boxes a (a x+1+k))
  obtain ⟨v,cv⟩ := (Classical.choose_spec (minimal _ (exists_cover F a (a x+1+k)))).1
  obtain ⟨q,le,w⟩ := recurrence (k:=k) (l:=a x+1) x rfl pos cv size B ok inj
  exact Nat.le_trans (Nat.add_le_add_left ((Classical.choose_spec
    (minimal _ (exists_cover F a k))).2 q w) _) le

theorem all_lists (F : Type u) [Field F] (xs : List Nat) :
    match xs with
    | [] => True
    | a::b => 0<a → prod_tail b ≤ tensorRank (D F a b) ∧
        ((∀ i, a ≤ entries b i) → Roots F (entries b) →
          tensorRank (D F a b) = prod_tail b ∧ Exact (D F a b) (prod_tail b) ∧
          ∀ r, HasSymRank (D F a b) r → prod_tail b ≤ r) := by
  cases xs with
  | nil => trivial
  | cons a b =>
    intro pos
    refine ⟨rank_list F a b pos,?_⟩
    intro mn roots
    obtain ⟨t,g⟩ := equality_list F a b pos mn roots
    refine ⟨t,g,?_⟩
    intro r q
    apply g.2.2
    have lift (j : Nat) (p : 0<j) (T : Tensor F j (b.length+1)) (y : HasSymRank T r) :
        HasTensorRank T r := by
      cases j with
      | zero => omega
      | succ j => exact hasTensorRank_of_hasSymRank y
    exact lift _ (by omega) _ q
end
end Mix
