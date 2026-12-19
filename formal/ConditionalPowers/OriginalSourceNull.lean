import ConditionalPowers.OriginalStoppedTangents
import ConditionalPowers.OriginalAnalyticNull
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import ConditionalPowers.PinSlabAddress
import ConditionalPowers.PinProductSlabs
import Mathlib.Tactic
noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSourceNull
open BernoulliPrepend TransferStops StoppedAffineProduct RealStopGeometry NormalizedWordOperator StoppedDoubleDeletion OriginalPulledCone
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
/-- Original positive Bernoulli weights and full affine span of the coded product force nullity for every nonzero analytic scalar on a connected open domain. Neither dimension, Fourier decay, nor absolute continuity of the singular source is used. -/
theorem ae (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {m B : ℝ} (hmin : 0 < m) (hd : ∀ i a, m ≤ d i a)
    (hB : 0 ≤ B) (hmax : ∀ i a, d i a ≤ B)
    (pad : ∀ i, A i) (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖RealStopGeometry.eval code x‖ ≤ R)
    (hp:∀ i a,0<p i {a})
    (full:∀ P:(∀ i,T i)→L[ℝ]ℝ,‖P‖=1→∃ x y,P (RealStopGeometry.eval code x)≠P (RealStopGeometry.eval code y))
    {U:Set (∀ i,T i)} (ou:IsOpen U) (conn:IsPreconnected U) {f:(∀ i,T i)→ℝ}
    (an:AnalyticOnNhd ℝ f U) (nontriv:∃ z∈U,f z≠0) :
    ∀ᵐ x ∂((addressLaw p).map (RealStopGeometry.eval code)).restrict U, f x≠0:=by
  have hcode : Measurable (RealStopGeometry.eval code) := measurable_pi_lambda _ fun i=>(hm i).comp (measurable_pi_apply i)
  letI:IsProbabilityMeasure ((addressLaw p).map (RealStopGeometry.eval code)):=Measure.isProbabilityMeasure_map hcode.aemeasurable
  letI:CompleteSpace (∀ i,T i):=FiniteDimensional.complete ℝ _
  let R':=max R 1
  have r:0<R':=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bounds (x):‖RealStopGeometry.eval code x‖≤R':=(hr x).trans (le_max_left _ _)
  have fine:=OriginalStoppedTangents.fine p L b code hm rec d hmin hd hB hmax pad hL bounds
  obtain ⟨S,α,hS,hα,slabs⟩:=PinSlab.unrestricted p hp L b code hm rec d hmin hd hB hmax pad hL hr full
  exact OriginalAnalyticNull.ae r (exp_pos B) fine ⟨S,α,hS,hα,fun P n c u hu _=>slabs P n c u hu⟩ ou conn an nontriv
#print axioms ae
end ConditionalPowers.OriginalSourceNull
