import ConditionalPowers.OriginalPinProductNull
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalNullReadout
open OriginalPinProductNull
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
def All (μ:Measure X):Prop:=∀ U:Set X,IsOpen U→IsPreconnected U→familyNull μ U
omit [NormedSpace ℝ X] in
theorem null_iff (μ:Measure X) {U:Set X} (ou:IsOpen U) {f:X→ℝ} :
    (∀ᵐ x ∂μ.restrict U,f x≠0) ↔ μ {x∈U|f x=0}=0:=by
  rw [ae_restrict_iff' ou.measurableSet,ae_iff];simp
theorem readout {μ:Measure X} (all:All μ) (P:X→L[ℝ]Y) (onto:Surjective P) {U:Set Y}
    (ou:IsOpen U) (conn:IsPreconnected (P ⁻¹' U)):familyNull (μ.map P) U:=by
  intro f an witness
  have pre:=ou.preimage P.continuous
  have az:AnalyticOnNhd ℝ (f∘P) (P ⁻¹' U):=fun x hx=>(an _ hx).comp (P.analyticAt x)
  obtain ⟨y,hy,ny⟩:=witness;obtain ⟨z,rfl⟩:=onto y
  have zero:=(null_iff μ pre).mp (all _ pre conn (f∘P) az ⟨z,hy,ny⟩)
  apply (null_iff _ ou).mpr
  have eq:{x∈U|f x=0}=U\(U ∩ f ⁻¹' ({0}:Set ℝ)ᶜ):=by ext x;simp
  have mzero:MeasurableSet {x∈U|f x=0}:=eq ▸ ou.measurableSet.diff
    (an.continuousOn.isOpen_inter_preimage ou isClosed_singleton.isOpen_compl).measurableSet
  rw [Measure.map_apply P.continuous.measurable mzero];exact zero
theorem equiv {μ:Measure X} (all:All μ) (e:X≃L[ℝ]Y):All (μ.map e):=by
  intro U ou conn
  exact readout all e.toContinuousLinearMap e.surjective ou (e.toHomeomorph.isPreconnected_preimage.mpr conn)
/-- Even if only the product of finite factor masses is normalized, each existing factor is equivalent to its true coordinate marginal. -/
theorem grouped [SecondCountableTopology Y] {ι:Type*} [Fintype ι] [DecidableEq ι] (m:ι→Measure Y) [∀ i,IsFiniteMeasure (m i)]
    (μ:Measure X) [IsProbabilityMeasure μ] (A:X≃L[ℝ](ι→Y)) (eq:μ.map A=Measure.pi m) (all:All μ)
    (i:ι) (y:Y) (r:ℝ):familyNull (m i) (ball y r):=by
  classical
  let P: X→L[ℝ]Y:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:ι=>Y) i).comp A.toContinuousLinearMap
  have sur:Surjective P:=fun y=>⟨A.symm (fun _=>y),by simp [P]⟩
  have pin:=readout all P sur (isOpen_ball (x:=y) (ε:=r)) ((convex_ball y r).linear_preimage P.toLinearMap).isPreconnected
  have map:μ.map P=(∏ j ∈ Finset.univ.erase i,m j univ) • m i:=by
    rw [←Measure.pi_map_eval m i,←eq,Measure.map_map (measurable_pi_apply i) A.continuous.measurable];rfl
  haveI:IsProbabilityMeasure (μ.map P):=Measure.isProbabilityMeasure_map P.continuous.measurable.aemeasurable
  have nz:(∏ j ∈ Finset.univ.erase i,m j univ)≠0:=by
    intro h;have bad:=measure_univ (μ:=μ.map P);rw [map,h,zero_smul] at bad;exact zero_ne_one bad
  intro f an test;apply (null_iff _ isOpen_ball).mpr
  have h:=(null_iff _ isOpen_ball).mp (pin f an test)
  rw [map,Measure.smul_apply,smul_eq_mul] at h;exact (mul_eq_zero.mp h).resolve_left nz
#print axioms equiv
#print axioms grouped
end ConditionalPowers.OriginalNullReadout
