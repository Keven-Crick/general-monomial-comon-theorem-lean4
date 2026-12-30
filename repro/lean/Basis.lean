import MonomialRank.UpperAndUnmixed
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m : Nat} {Z : Type}
set_option maxHeartbeats 2500000
def sup (s : Fin r → Prop) (c : Fin r → F) := ∀ j, ¬ s j → c j = 0
def val (T : Fin r → Z → F) (c : Fin r → F) (z : Z) := finSum r (fun j => c j * T j z)
def rep (T : Fin r → Z → F) (s : Fin r → Prop) (v : Z → F) :=
  ∃ c, sup s c ∧ ∀ z, val T c z = v z
def free (T : Fin r → Z → F) (s : Fin r → Prop) :=
  ∀ c, sup s c → (∀ z, val T c z = 0) → ∀ i, c i = 0

theorem lin {T : Fin r → Z → F} {s : Fin r → Prop}
    (V : Fin m → Z → F) (h : ∀ j, rep T s (V j)) (c : Fin m → F) :
    rep T s (val V c) := by
  classical
  let b := fun i => Classical.choose (h i)
  have B (i) : sup s (b i) ∧ ∀ z, val T (b i) z = V i z := Classical.choose_spec (h i)
  refine ⟨fun j => finSum m (fun i => c i * b i j),?_,?_⟩
  · intro j hj
    simp only [fun i => (B i).1 j hj,Field.mul_zero,finSum_const_zero]
  · intro z
    unfold val
    simp only [← finSum_mul_right,Field.mul_assoc]
    rw [finSum_swap]
    apply finSum_congr;intro i
    rw [finSum_mul_left];exact congrArg (c i * ·) ((B i).2 z)

theorem erase {T : Fin r → Z → F} {s : Fin r → Prop} {b : Fin r → F}
    {i : Fin r} (nz : b i ≠ 0) (hb : sup s b) (eq : ∀ z, val T b z = 0)
    {v : Z → F} (h : rep T s v) : rep T (fun j => s j ∧ j ≠ i) v := by
  obtain ⟨c,hc,t⟩ := h
  let a := c i * Field.inv (b i)
  refine ⟨fun j => c j - a * b j,?_,?_⟩
  · intro j ne;dsimp only
    by_cases g : j = i
    · subst j;unfold a;rw [Field.mul_assoc,Field.inv_mul_cancel nz,Field.mul_one,Field.sub_self]
    · have e : ¬ s j := fun z => ne ⟨z,g⟩
      rw [hc _ e,hb _ e,Field.mul_zero,Field.sub_self]
  · intro z
    unfold val at *
    simp only [Field.sub_mul,Field.mul_assoc,finSum_sub,finSum_mul_left,eq,t,Field.mul_zero,Field.sub_zero]

theorem basis (T : Fin r → Z → F) (A : Fin r → Prop) :
    ∃ s, free T s ∧ (∀ i, rep T s (T i)) ∧
    ∀ i, A i → rep T (fun j => s j ∧ A j) (T i) := by
  classical
  suffices go : ∀ n (s : Fin r → Prop), cardFin r s ≤ n → (∀ i, rep T s (T i)) →
      (∀ i, A i → rep T (fun j => s j ∧ A j) (T i)) →
      ∃ s, free T s ∧ (∀ i, rep T s (T i)) ∧
      ∀ i, A i → rep T (fun j => s j ∧ A j) (T i) by
    have unit (i) (s : Fin r → Prop) (hi : s i) : rep T s (T i) := by
      refine ⟨fun j => if j=i then 1 else 0,?_,?_⟩
      · intro j h; simp [show j≠i from fun e => h (e.symm ▸ hi)]
      · intro z;unfold val
        rw [← finSum_ite_eq r i (fun j => T j z)]
        apply finSum_congr;intro j;by_cases e : j=i <;> simp [e,Field.one_mul,Field.zero_mul]
    exact go _ (fun _ => True) (Nat.le_refl _) (fun i => unit i _ trivial)
      (fun i hi => unit i _ ⟨trivial,hi⟩)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s size all act
    by_cases ok : free T s
    · exact ⟨s,ok,all,act⟩
    unfold free at ok
    obtain ⟨b,e⟩ := Classical.not_forall.mp ok
    obtain ⟨hb,e⟩ := Classical.not_imp.mp e
    obtain ⟨eq,e⟩ := Classical.not_imp.mp e
    obtain ⟨j,nz⟩ := Classical.not_forall.mp e
    have pick : ∃ i, b i ≠ 0 ∧ (A i → ∀ l, ¬ A l → b l = 0) := by
      by_cases h : ∀ l, ¬ A l → b l = 0
      · exact ⟨j,nz,fun _ => h⟩
      obtain ⟨l,t⟩ := Classical.not_forall.mp h
      obtain ⟨u,v⟩ := Classical.not_imp.mp t
      exact ⟨l,v,fun a => False.elim (u a)⟩
    obtain ⟨i,ni,g⟩ := pick
    have si : s i := Classical.byContradiction (fun h => ni (hb i h))
    rw [cardFin_split_idx i s] at size
    simp only [si, ↓reduceIte] at size
    refine ih _ (show cardFin r (fun j => s j ∧ j ≠ i) < n by omega)
      _ (Nat.le_refl _) (fun l => erase ni hb eq (all l)) ?_
    intro l al
    by_cases p : A i
    · have ub : sup (fun j => s j ∧ A j) b := by
        intro k h
        by_cases a : A k
        · exact hb k (fun w => h ⟨w,a⟩)
        exact g p k a
      obtain ⟨c,hc,t⟩ := erase ni ub eq (act l al)
      exact ⟨c,fun k f => hc k (fun w => f ⟨⟨w.1.1,w.2⟩,w.1.2⟩),t⟩
    obtain ⟨c,hc,t⟩ := act l al
    exact ⟨c,fun k f => hc k (fun w => f ⟨⟨w.1,fun e => p (e ▸ w.2)⟩,w.2⟩),t⟩

theorem unique {s : Fin r → Prop} {T : Fin r → Z → F} (fr : free T s)
    {c b : Fin r → F} (hc : sup s c) (hb : sup s b)
    (eq : ∀ z, val T c z = val T b z) : ∀ j, c j = b j := by
  have h := fr (fun i => c i - b i) (by
    intro i hi;dsimp only;rw [hc i hi,hb i hi,Field.sub_self]) (by
    intro z;unfold val at *
    simp only [Field.sub_mul,finSum_sub,eq,Field.sub_self])
  exact fun i => Field.eq_of_sub_eq_zero (h i)
end
end Mix
