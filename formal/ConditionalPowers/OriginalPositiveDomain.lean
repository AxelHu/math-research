import ConditionalPowers.OriginalAddressGroups
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalPositiveDomain
open BernoulliPrepend TransferStops
variable {A:Type*} [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
theorem letters (p:Measure A) [IsProbabilityMeasure p] (pos:∀ a,0<p {a}):
    Measure.IsOpenPosMeasure (Measure.infinitePi (fun _:ℕ=>p)):=by
  constructor;intro U ou hU;obtain ⟨x,hx⟩:=hU
  obtain ⟨s,t,ht,sub⟩:∃ (s:Finset ℕ) (t:ℕ→Set A),(∀ i,t i∈𝓝 (x i)) ∧ Set.pi s t⊆U:=by
    have nh:=ou.mem_nhds hx;rwa [nhds_pi,Filter.mem_pi,exists_finite_iff_finset] at nh
  have inc:Set.pi (s:Set ℕ) (fun i=>{x i})⊆U:=fun y hy=>sub fun i hi=>(show y i=x i from hy i hi) ▸ mem_of_mem_nhds (ht i)
  apply ne_of_gt;apply lt_of_lt_of_le _ (measure_mono inc)
  rw [Measure.infinitePi_pi _ (fun i _=>measurableSet_singleton _)]
  exact (Finset.prod_ne_zero_iff.mpr fun i _=>(pos (x i)).ne').bot_lt
variable {J:Type*} [Fintype J] {W:J→Type*} [∀ j,TopologicalSpace (W j)]
    [∀ j,MeasurableSpace (W j)] [∀ j,MeasurableSingletonClass (W j)]
theorem support (p:∀ j,Measure (W j)) [∀ j,IsProbabilityMeasure (p j)] (pos:∀ j a,0<p j {a}):
    Measure.IsOpenPosMeasure (addressLaw p):=by
  letI:∀ j,Measure.IsOpenPosMeasure (Measure.infinitePi (fun _:ℕ=>p j)):=fun j=>letters (p j) (pos j)
  rw [OriginalAddressGroups.addresses];infer_instance
theorem normalization {X:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y:Type*} [MeasurableSpace Y] (p:∀ j,Measure (W j)) [∀ j,IsProbabilityMeasure (p j)] (pos:∀ j a,0<p j {a})
    (F:Addr W→X) (mF:Measurable F) (cont:Continuous F) {O:Set X} (ou:IsOpen O) (hit:∃ x,F x∈O)
    (G:X→Y) (mG:Measurable G):
    let ν:=(addressLaw p).map F
    ∃ c:ℝ≥0,0<c ∧ IsProbabilityMeasure (c • (ν.restrict O).map G):=by
  intro ν
  letI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map mF.aemeasurable
  letI:=support p pos
  have nz:ν O≠0:=by
    rw [show ν O=addressLaw p (F ⁻¹' O) from Measure.map_apply mF ou.measurableSet]
    exact (ou.preimage cont).measure_ne_zero _ hit
  let c:ℝ≥0:=(ν O).toNNReal⁻¹
  have nc:(ν O).toNNReal≠0:=(ENNReal.toNNReal_ne_zero).mpr ⟨nz,measure_ne_top _ _⟩
  refine ⟨c,inv_pos.mpr (pos_iff_ne_zero.mpr nc),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.map_apply mG MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  change (c:ℝ≥0∞)*ν O=1
  dsimp [c];rw [ENNReal.coe_inv nc,ENNReal.coe_toNNReal (measure_ne_top _ _),ENNReal.inv_mul_cancel nz (measure_ne_top _ _)]
#print axioms support
#print axioms normalization
end ConditionalPowers.OriginalPositiveDomain
