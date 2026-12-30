import Drop
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

theorem price {a : Hist n} {v : Fin r → Fin k → Fin n → F}
    (cv : Cover a v) (b : Fin m → Hist n) (ok : ∀ i, valid a k (b i))
    (s : Fin r → Prop)
    (cutoff : ∀ c d, sup s d → (∀ w, val (fun j => pureTensor (v j)) d w = mix b c w) →
      ∀ i, c i = 0) : m + cardFin r s ≤ r := by
  classical
  obtain ⟨e,_,_,sur⟩ := cardFin_enum r (fun i => ¬s i)
  let A := fun i => Classical.choose (cv _ (ok i))
  have h (i w) : val (fun j => pureTensor (v j)) (A i) w = monomialTensor (b i) w :=
    Classical.choose_spec (cv _ (ok i)) w
  have cnt := cardFin_add_compl r s
  by_cases g : m + cardFin r s ≤ r
  · exact g
  obtain ⟨c,⟨i,ci⟩,kc⟩ := exists_nonzero_kernel_field _ m
    (show cardFin r (fun i => ¬s i) < m by omega) (fun u j => A j (e u))
  let d := fun j => finSum m (fun i => c i * A i j)
  exfalso;apply ci
  refine cutoff c d ?_ ?_ i
  · intro j hj;obtain ⟨u,rfl⟩ := sur j hj
    exact (finSum_congr (fun i => Field.mul_comm _ _)).trans (kc u)
  · intro w;unfold mix val d;unfold val at h
    simp only [← finSum_mul_right,Field.mul_assoc]
    rw [finSum_swap];apply finSum_congr;intro i
    rw [finSum_mul_left,h]

theorem small {a : Hist n} {v : Fin r → Fin k → Fin n → F}
    (cv : Cover a v) (b : Fin m → Hist n) (ok : ∀ i, valid a k (b i))
    (inj : ∀ i j, b i=b j → i=j) : m ≤ r := by
  have h := price cv b ok (fun _ => False) (by
    intro c d sd e i
    obtain ⟨w,t⟩ := word (ok i).1
    rw [← select inj c t,← e]
    simp only [val,fun j => sd j (fun p => p),Field.zero_mul,finSum_const_zero])
  omega

theorem recurrence {a : Hist n} (x : Fin n) (hx : a x + 1 = l) (hp : 0 < a x)
    {v : Fin r → Fin (l+k) → Fin n → F} (cv : Cover a v)
    (size : l+k ≤ finSumNat n a)
    (b : Fin m → Hist n) (ok : ∀ i, valid a (l+k) (b i))
    (inj : ∀ i j, b i=b j → i=j) :
    ∃ q, m+q ≤ r ∧ ∃ u : Fin q → Fin k → Fin n → F, Cover a u := by
  classical
  let P := fun i => headV (l:=l) (k:=k) (v i)
  let U := fun i => tailV (l:=l) (k:=k) (v i)
  let T := fun i => pureTensor (U i)
  let A := fun j => Active x (P j)
  obtain ⟨s,fr,all,act⟩ := basis T A
  have hl : 0 < l := by omega
  refine ⟨cardFin r s,price cv b ok s ?_,?_⟩
  · intro c d sd e
    refine cut a x hx hp ok inj P s fr ?_ c d sd ?_
    · intro z vz lt
      obtain ⟨f,y,w⟩ := slice x hl cv size vz
      let R := fun j => s j ∧ A j
      let V := fun i => if h : A i then T i else fun _ => (0:F)
      have eV (i) : rep T R (V i) := by
        unfold V;split
        · exact act i (by assumption)
        exact ⟨fun _ => 0,fun _ _ => rfl,fun z => by simp only [val,Field.zero_mul,finSum_const_zero]⟩
      have E : val V f = monomialTensor (d:=k) z := by
        funext w1;rw [← y w1]
        apply finSum_congr;intro i
        by_cases p : A i
        · simp only [V,p,↓reduceDIte];rfl
        · simp only [w lt i p,Field.zero_mul]
      rw [← E];exact lin V eV f
    · intro p z
      rw [← e];apply finSum_congr;intro j;dsimp only
      rw [productCat,Field.mul_assoc];rfl
  · obtain ⟨e,h,i,j⟩ := cardFin_enum r s
    refine ⟨fun t => U (e t),?_⟩
    intro z vz
    obtain ⟨c,y,_⟩ := slice x hl cv size vz
    obtain ⟨d,sd,eq⟩ := lin T all c
    refine ⟨fun i => d (e i),fun w => ?_⟩
    rw [← y w]
    change _ = val T c w
    rw [← eq]
    exact (finSum_restrict_pred s (fun j => d j * T j w)
      (fun j hj => by simp only [sd j hj,Field.zero_mul]) e h i j).symm

end
end Mix
