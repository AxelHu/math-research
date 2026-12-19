import MultiplicativeConvolutions.ActualStateCylinder
import Mathlib.Probability.Kernel.Composition.Prod

/-! Markov-kernel form of the continuous-time signed renewal dynamics.
Time zero is the identity at every physical (nonnegative-delay) state. -/
noncomputable section
namespace MultiplicativeConvolutions.PhysicalRenewalKernel
open Set Finset MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.RenewalMarkovLaw
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped ENNReal

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
  (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

def renewalKernel (t : ℝ) : Kernel (State I) (State I) :=
  (Kernel.id ×ₖ Kernel.const (State I) (Measure.pi (fun i=>law (μ i)))).map
    (fun p=>advance s ha hA t p.1 p.2)

omit [∀ i,NeZero (n i)] in
theorem renewalKernel_apply (t : ℝ) (c : State I) :
    renewalKernel s ha hA μ t c =
      (Measure.pi (fun i=>law (μ i))).map (advance s ha hA t c) := by
  rw [renewalKernel,Kernel.map_apply _ (measurable_advance s ha hA t),Kernel.prod_apply,
    Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod]
  have h : Measurable (Prod.mk c : Path n→State I×Path n) := measurable_const.prodMk measurable_id
  exact Measure.map_map (measurable_advance s ha hA t) h

omit [∀ i,NeZero (n i)] in
instance (t : ℝ) : IsMarkovKernel (renewalKernel s ha hA μ t) := by
  constructor
  intro c
  rw [renewalKernel_apply]
  exact Measure.isProbabilityMeasure_map ((measurable_advance s ha hA t).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

omit [∀ i,NeZero (n i)] in
theorem kernel_lintegral (t : ℝ) (c : State I) {f : State I→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z,f z ∂renewalKernel s ha hA μ t c) =
      ∫⁻ x,f (advance s ha hA t c x) ∂Measure.pi (fun i=>law (μ i)) := by
  rw [renewalKernel_apply]
  have H : Measurable (advance s ha hA t c) :=
    (measurable_advance s ha hA t).comp (measurable_const.prodMk measurable_id)
  exact lintegral_map hf H

theorem kernel_semigroup (t : ℝ) {b : ℝ} (hb : 0≤b) :
    renewalKernel s ha hA μ (t+b) =
      renewalKernel s ha hA μ b ∘ₖ renewalKernel s ha hA μ t := by
  apply Kernel.ext_fun
  intro c f hf
  rw [Kernel.lintegral_comp _ _ _ hf,kernel_lintegral _ _ _ _ _ _ hf,
    kernel_lintegral _ _ _ _ _ _ hf.lintegral_kernel]
  simp_rw [kernel_lintegral _ _ _ _ _ _ hf]
  exact actual_markov_semigroup s ha hA μ t hb c f hf

omit [Fintype I] [∀ i,NeZero (n i)] in
theorem advance_zero (c : State I) (hc : ∀ i,0≤(c i).1) (x : Path n) :
    advance s ha hA 0 c x=c := by
  funext i
  have hcut : stateCut s ha hA 0 c x i=0 := by
    have H : 0-(c i).1≤elapsed (clockDuration (s i)) (x i) 0 := by simpa [elapsed] using hc i
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cut _ ha (hA i) _ _) H)
  simp [advance,hcut,elapsed,prefixSlope]

omit [∀ i,NeZero (n i)] in
theorem kernel_zero_on_physical (c : State I) (hc : ∀ i,0≤(c i).1) :
    renewalKernel s ha hA μ 0 c=Measure.dirac c := by
  rw [renewalKernel_apply]
  have H : advance s ha hA 0 c=(fun _=>c) := funext (advance_zero s ha hA c hc)
  rw [H,Measure.map_const,measure_univ,one_smul]

end MultiplicativeConvolutions.PhysicalRenewalKernel
