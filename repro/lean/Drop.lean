import Words
open MonomialRank
namespace Mix
noncomputable section
universe u
variable {F : Type u} [Field F] {r m n l k : Nat}
set_option maxHeartbeats 4500000

def mix (b : Fin m → Hist n) (c : Fin m → F) (w : Wd n k) : F :=
  val (fun i => monomialTensor (b i)) c w
theorem select {b : Fin m → Hist n} (inj : ∀ i j, b i = b j → i=j)
    (c : Fin m → F) {w : Wd n k} {i} (e : ∀ j, countVal w j = b i j) :
    mix b c w = c i := by
  unfold mix val
  rw [← finSum_ite_eq m i c]
  apply finSum_congr; intro j;dsimp only
  by_cases h : j=i
  · subst j;rw [(monomialTensor_eq_one_iff _ _).mpr e];simp [Field.mul_one]
  have g : ¬ ∀ a, countVal w a = b j a :=
    fun z => h (inj _ _ (funext (fun a => (z a).symm.trans (e a))))
  rw [(monomialTensor_eq_zero_iff _ _).mpr g];simp [h,Field.mul_zero]
theorem agree (w v : Wd n k) (e : ∀ i, countVal w i = countVal v i)
    (b : Hist n) : monomialTensor (F:=F) b w = monomialTensor b v := by
  unfold monomialTensor;simp only [e];split <;> simp_all only

theorem cut {b : Fin m → Hist n} {T : Fin r → Wd n k → F}
    (a : Hist n) (x : Fin n) (hx : a x + 1 = l) (hp : 0 < a x)
    (ok : ∀ i, valid a (l+k) (b i)) (inj : ∀ i j, b i = b j → i=j)
    (P : Fin r → Fin l → Fin n → F)
    (s : Fin r → Prop) (fr : free T s)
    (tails : ∀ z, valid a k z → z x < a x →
      rep T (fun j => s j ∧ Active x (P j)) (monomialTensor z))
    (c : Fin m → F) (d : Fin r → F) (hs : sup s d)
    (eq : ∀ p : Wd n l, ∀ z : Wd n k,
      val T (fun j => d j * pureTensor (P j) p) z = mix b c (appendFin p z)) :
    ∀ i, c i = 0 := by
  have sp (p : Wd n l) : sup s (fun j => d j * pureTensor (P j) p) :=
    fun j hj => by simp only [hs j hj,Field.zero_mul]
  let X : Wd n l := fun _ => x
  have cap : countVal X x = l := by
    rw [countVal_eq_cardFin]
    exact (cardFin_congr (Q:=fun _ => True) (fun i => iff_true_intro rfl)).trans (cardFin_true _)
  have van := fr _ (sp X) (by
    intro z;rw [eq];unfold mix val
    have g (i) : monomialTensor (F:=F) (b i) (appendFin X z) = 0 := by
      apply (monomialTensor_eq_zero_iff _ _).mpr
      intro t;have e := t x;rw [countVal_appendFin,cap] at e
      have := (ok i).2 x;omega
    simp only [g,Field.mul_zero,finSum_const_zero])
  have kill (i) (act : Active x (P i)) : d i = 0 := by
    apply Classical.byContradiction;intro nz
    obtain ⟨p,pp,pn⟩ := act
    rw [countVal_eq_cardFin] at pp
    obtain ⟨j,pj⟩ := exists_of_cardFin_pos pp
    obtain ⟨q,pq⟩ := finProd_eq_zero_iff.mp ((Field.mul_eq_zero (van i)).resolve_left nz)
    let y := fun t => p (swapIdx q j t)
    have same : ∀ z, val T (fun i => d i * pureTensor (P i) p) z =
        val T (fun i => d i * pureTensor (P i) y) z := by
      intro z;rw [eq,eq];unfold mix val
      apply finSum_congr;intro t;congr 1
      apply agree;intro u
      rw [countVal_appendFin,countVal_appendFin,countVal_swapIdx]
    have e := unique fr (sp p) (sp y) same i
    have zero : pureTensor (P i) y = 0 :=
      finProd_eq_zero_of_exists (j:=q) (by change P i q (p (swapIdx q j q)) = 0; simp only [swapIdx,↓reduceIte,pj];exact pq)
    exact Field.mul_ne_zero nz pn (e.trans (by rw [zero,Field.mul_zero]))
  have marked (i) (u : 0 < b i x) : c i = 0 := by
    obtain ⟨p,bp,mp⟩ := fill (k:=0) (l:=l) (a:=b i) (b:=fun _ => 0) x (by omega)
      ⟨finSumNat_zero _,fun _ => Nat.zero_le _⟩ (by rw [(ok i).1];omega)
    let t := fun j => b i j - countVal p j
    have E (j) : countVal p j + t j = b i j := Nat.add_sub_of_le (by have := bp j;omega)
    have len := finSumNat_congr E
    rw [finSumNat_add,countVal_sum,(ok i).1] at len
    obtain ⟨z,hz⟩ := word (b:=t) (k:=k) (by omega)
    rw [← select inj c (w:=appendFin p z) (i:=i) (fun j => by rw [countVal_appendFin,hz,E]),← eq]
    have zero (j) : d j * pureTensor (P j) p = 0 := by
      by_cases g : pureTensor (P j) p = 0
      · rw [g,Field.mul_zero]
      rw [kill j ⟨p,mp u,g⟩,Field.zero_mul]
    simp only [val,zero,Field.zero_mul,finSum_const_zero]
  have vanish (p : Wd n l) (z : Wd n k) : mix b c (appendFin p z) = 0 := by
    let A := fun j => s j ∧ Active x (P j)
    let U := fun i (z : Wd n k) => c i * monomialTensor (b i) (appendFin p z)
    have h (i) : rep T A (U i) := by
      by_cases g : ∃ z, U i z ≠ 0
      · obtain ⟨w,t⟩ := g
        have e : ∀ j, countVal (appendFin p w) j = b i j := by
          apply Classical.byContradiction;intro e
          exact t (by unfold U;rw [(monomialTensor_eq_zero_iff _ _).mpr e,Field.mul_zero])
        have lt : countVal w x < a x := by
          have g : b i x = 0 := Nat.eq_zero_of_not_pos (fun r => t (by unfold U;rw [marked i r,Field.zero_mul]))
          have y := e x;rw [countVal_appendFin] at y;omega
        obtain ⟨v,hv,ev⟩ := tails (countVal w) ⟨countVal_sum _,fun j => by
          have y := e j;rw [countVal_appendFin] at y;have := (ok i).2 j;omega⟩ lt
        refine ⟨fun j => c i * v j,fun j hj => by simp only [hv j hj,Field.mul_zero],?_⟩
        intro y;unfold U val;unfold val at ev
        simp only [Field.mul_assoc,finSum_mul_left,ev]
        congr 1
        have E : ∀ j, b i j = countVal p j + countVal w j :=
          fun j => (e j).symm.trans (countVal_appendFin _ _ _)
        unfold monomialTensor;simp only [countVal_appendFin,E,Nat.add_left_cancel_iff];split <;> simp_all only
      exact ⟨fun _ => 0,fun _ _ => rfl,fun z => by
        have e : U i z = 0 := Classical.byContradiction (fun w => g ⟨z,w⟩)
        simp only [e,val,Field.zero_mul,finSum_const_zero]⟩
    obtain ⟨v,hv,ev⟩ := lin U h (fun _ => (1:F))
    have same (y) : val T (fun i => d i * pureTensor (P i) p) y = val T v y := by
      rw [eq,ev];simp only [mix,val,U,Field.one_mul]
    have zz := unique fr (sp p) (show sup s v from fun j e => hv j (fun a => e a.1)) same
    have zero (j) : d j * pureTensor (P j) p = 0 := by
      by_cases a : Active x (P j)
      · rw [kill j a,Field.zero_mul]
      exact (zz j).trans (hv j (fun w => a w.2))
    rw [← eq];simp only [val,zero,Field.zero_mul,finSum_const_zero]
  intro i
  obtain ⟨p,bp,_⟩ := fill (k:=0) (l:=l) (a:=b i) (b:=fun _ => 0) x (by omega)
    ⟨finSumNat_zero _,fun _ => Nat.zero_le _⟩ (by rw [(ok i).1];omega)
  let t := fun j => b i j - countVal p j
  have E (j) : countVal p j + t j = b i j := Nat.add_sub_of_le (by have := bp j;omega)
  have len := finSumNat_congr E
  rw [finSumNat_add,countVal_sum,(ok i).1] at len
  obtain ⟨z,hz⟩ := word (b:=t) (k:=k) (by omega)
  rw [← select inj c (w:=appendFin p z) (i:=i) (fun j => by rw [countVal_appendFin,hz,E])]
  exact vanish p z

end
end Mix
