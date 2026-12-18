import MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity

/-! Two-way bounded ambiguity for actual entropy under arbitrary shifts
of the same scale, with no nesting assumption and only a.e. bounds. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualGridEntropyComparison

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open MultiplicativeConvolutions.ActualObservationChain
open scoped Classical ENNReal BigOperators

theorem actual_entropy_two_lists {X A B : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [Fintype A] [Fintype B] (Q : Measure X) [IsProbabilityMeasure Q]
    (f : X→A) (g : X→B) (hf : Measurable f) (hg : Measurable g)
    (S : A→Finset B) (T : B→Finset A) {K J : ℕ}
    (hS : ∀ᵐ x ∂Q,g x∈S (f x)) (hT : ∀ᵐ x ∂Q,f x∈T (g x))
    (hK : ∀ a,(S a).card≤K) (hJ : ∀ b,(T b).card≤J) :
    obsEntropy Q g≤obsEntropy Q f+Real.log K ∧
      obsEntropy Q f≤obsEntropy Q g+Real.log J := by
  let j := joint Q f g
  have h1 : marginal j=obsWeight Q f := funext (actual_marginal_fst Q f g hf hg)
  have h2 : marginal (fun b a=>j a b)=obsWeight Q g := funext (actual_marginal_snd Q f g hf hg)
  have zero_of_ae (a : A) (b : B)
      (h : ∀ᵐ x ∂Q,¬(f x=a ∧ g x=b)) : j a b=0 := by
    have hA : ∀ᵐ x ∂Q,x∉(fun x=>(f x,g x)) ⁻¹' ({(a,b)} : Set (A×B)) :=
      h.mono (fun x hx hy=>hx (Prod.mk.inj hy))
    have hm : Q ((fun x=>(f x,g x)) ⁻¹' ({(a,b)} : Set (A×B)))=0 := by
      simpa only [not_not] using ae_iff.mp hA
    simp [j,joint,obsWeight,hm]
  have H := finite_encoding_loss j (fun _ _=>ENNReal.toReal_nonneg)
    (by simp_rw [h1]; exact obsWeight_sum Q f hf)
    (by simp_rw [h2]; exact obsWeight_sum Q g hg) S T
    (fun a b hb=>zero_of_ae a b (hS.mono fun x hx he=>hb (by simpa [he.1,he.2] using hx)))
    (fun a b ha=>zero_of_ae a b (hT.mono fun x hx he=>ha (by simpa [he.1,he.2] using hx))) hK hJ
  rw [h1,h2] at H
  exact H

theorem grid_shift_entropy_close {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (F : X→I→ℝ) (hF : Measurable F) {r : ℝ} (hr : 0<r) (u v : I→ℝ) (K L : ℕ)
    (hK : ∀ᵐ x ∂Q,∀ i,-(K:ℝ)≤r*F x i+u i ∧ r*F x i+u i≤(K:ℝ))
    (hL : ∀ᵐ x ∂Q,∀ i,-(L:ℝ)≤r*F x i+v i ∧ r*F x i+v i≤(L:ℝ)) :
    let f := fun x=>floorWord K (fun i=>r*F x i+u i)
    let g := fun x=>floorWord L (fun i=>r*F x i+v i)
    |obsEntropy Q g-obsEntropy Q f|≤Real.log (5^(Fintype.card I):ℕ) := by
  intro f g
  obtain ⟨S,hScard,hSmem⟩ := coarse_list_given_fine_index hr.le hr le_rfl v u (Set.range F)
  obtain ⟨T,hTcard,hTmem⟩ := coarse_list_given_fine_index hr.le hr le_rfl u v (Set.range F)
  let S' (a : GridWord I K) := pullList L (S (integerWord a))
  let T' (a : GridWord I L) := pullList K (T (integerWord a))
  have hf : Measurable f := (measurable_floorWord K).comp <|
    measurable_pi_lambda _ fun i=>(measurable_const.mul ((measurable_pi_apply i).comp hF)).add measurable_const
  have hg : Measurable g := (measurable_floorWord L).comp <|
    measurable_pi_lambda _ fun i=>(measurable_const.mul ((measurable_pi_apply i).comp hF)).add measurable_const
  have hS : ∀ᵐ x ∂Q,g x∈S' (f x) := by
    filter_upwards [hK,hL] with x hk hl
    apply pullList_mem.mpr
    rw [grid_to_integers K r u (F x) hk,grid_to_integers L r v (F x) hl]
    exact hSmem (F x) ⟨x,rfl⟩
  have hT : ∀ᵐ x ∂Q,f x∈T' (g x) := by
    filter_upwards [hK,hL] with x hk hl
    apply pullList_mem.mpr
    rw [grid_to_integers K r u (F x) hk,grid_to_integers L r v (F x) hl]
    exact hTmem (F x) ⟨x,rfl⟩
  have h := actual_entropy_two_lists Q f g hf hg S' T' hS hT
    (fun a=>(pullList_card _ _).trans (hScard (integerWord a)))
    (fun b=>(pullList_card _ _).trans (hTcard (integerWord b)))
  exact abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩

end MultiplicativeConvolutions.ActualGridEntropyComparison
