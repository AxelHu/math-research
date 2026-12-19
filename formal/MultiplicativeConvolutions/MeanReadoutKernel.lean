import MultiplicativeConvolutions.FiniteReadoutKernel
import MultiplicativeConvolutions.IntegratedAffinePrefix

/-! Observe the same stopped word with independent shifts of possibly
different dimensions; integrate the uniform list bound without ever
identifying the two origin distributions. -/
noncomputable section
namespace MultiplicativeConvolutions.MeanReadoutKernel
open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteReadoutKernel
open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.AffinePrefixReport
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CalendarInformationBounds
open scoped Classical ENNReal BigOperators

private theorem integrate_same_law {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    {S : Measure U} {Q : Measure X} {F : U→X} (h : MeasurePreserving F S Q)
    (f : X→ℝ) (hf : Integrable f Q) : (∫ u,f (F u) ∂S)=∫ x,f x ∂Q := by
  have hm : AEStronglyMeasurable f (S.map F) := h.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [←integral_map h.measurable.aemeasurable hm,h.map_eq]

theorem integrate_two_origins {U V X : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace X]
    (S : Measure U) (R : Measure V) (Q : Measure X) [IsProbabilityMeasure S] [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (f : U×X→ℝ) (g : V×X→ℝ) (hf : Integrable f (S.prod Q)) (hg : Integrable g (R.prod Q))
    (c : ℝ) (hh : ∀ u v x,f (u,x)≤g (v,x)+c) :
    (∫ z,f z ∂S.prod Q)≤(∫ z,g z ∂R.prod Q)+c := by
  let M := (S.prod R).prod Q
  let F : (U×V)×X→U×X := Prod.map Prod.fst id
  let G : (U×V)×X→V×X := Prod.map Prod.snd id
  have hF : MeasurePreserving F M (S.prod Q) := (measurePreserving_fst (μ:=S) (ν:=R)).prod (MeasurePreserving.id Q)
  have hG : MeasurePreserving G M (R.prod Q) := (measurePreserving_snd (μ:=S) (ν:=R)).prod (MeasurePreserving.id Q)
  haveI : IsProbabilityMeasure M := by unfold M;infer_instance
  have h₁ := hF.integrable_comp_of_integrable hf
  have h₂ := hG.integrable_comp_of_integrable hg
  have h₃ := integral_mono h₁ (h₂.add (integrable_const c)) (fun z=>hh z.1.1 z.1.2 z.2)
  change (∫ z,(f ∘ F) z ∂M)≤∫ z,(g ∘ G) z+c ∂M at h₃
  rw [integral_add h₂ (integrable_const c),integral_const,probReal_univ,one_smul] at h₃
  simpa only [Function.comp_def,integrate_same_law hF f hf,integrate_same_law hG g hg] using h₃

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
  (F : X→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)

attribute [local irreducible] affineAt
include hF hPos in
theorem integrable_affine_joint (A : J→I→ℝ) (S : Measure (J→ℝ)) [IsProbabilityMeasure S]
    (n a : ℝ) : Integrable (fun z : (J→ℝ)×X=>affineAt A C μ g e hδ hE n a (F z.2) z.1) (S.prod Q) := by
  let T (z : (J→ℝ)×X) : (State I×Flat V)×(J→ℝ) := (F z.2,z.1)
  have hm : Measurable T := (hF.comp measurable_snd).prodMk measurable_fst
  refine Integrable.of_bound ((measurable_affineAt A C μ g e hδ hE n a).comp hm).aestronglyMeasurable (wordBudget m δ n) ?_
  exact ((Measure.quasiMeasurePreserving_snd (μ:=S) (ν:=Q)).ae hPos).mono fun z hz=>by
    have h := affineAt_band A C μ g e hδ hE n a (F z.2) z.1 hz
    rw [Real.norm_of_nonneg h.1];exact h.2

include hF hPos in
theorem kernel_mean_le (A : J→I→ℝ) (B : K→I→ℝ) (hk : LinearMap.ker (matrixLinear B)≤LinearMap.ker (matrixLinear A)) :
    ∃ c : ℝ,∀ (S : Measure (J→ℝ)) [IsProbabilityMeasure S] (R : Measure (K→ℝ)) [IsProbabilityMeasure R] (n a : ℝ),
      affineMean A C μ g e hδ hE Q F S n a≤affineMean B C μ g e hδ hE Q F R n a+c := by
  obtain ⟨c,hc⟩ := affine_kernel_bound C μ g e hδ hE A B hk
  refine ⟨c,fun S _ R _ n a=>?_⟩
  exact integrate_two_origins S R Q _ _ (integrable_affine_joint C μ g e hδ hE Q F hF hPos A S n a)
    (integrable_affine_joint C μ g e hδ hE Q F hF hPos B R n a) c (fun u v x=>hc (F x) n a u v)

end MultiplicativeConvolutions.MeanReadoutKernel
