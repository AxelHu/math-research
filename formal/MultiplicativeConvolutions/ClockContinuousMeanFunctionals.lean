import MultiplicativeConvolutions.CompactClockHarmonic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! On the bounded continuous functions of the compact state space,
evaluation and expectation under any probability law are continuous
for the supremum norm. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockContinuousMeanFunctionals

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.CompactClockHarmonic
open scoped BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {C : Set X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem liftObservable_band (f : C →ᵇ ℝ) (z : X) : |liftObservable C f z|≤‖f‖ := by
  unfold liftObservable
  split
  · exact f.norm_coe_le_norm _
  · simp

omit [MeasurableSpace X] [BorelSpace X] in
theorem liftObservable_difference (f g : C →ᵇ ℝ) (z : X) :
    |liftObservable C f z-liftObservable C g z|≤dist f g := by
  unfold liftObservable
  by_cases hz : z∈C
  · rw [dif_pos hz,dif_pos hz,dist_eq_norm]
    exact (f-g).norm_coe_le_norm ⟨z,hz⟩
  · simp [hz,dist_nonneg]

def meanLift (Q : Measure X) (f : C →ᵇ ℝ) : ℝ :=
  ∫ z,liftObservable C f z ∂Q

theorem meanLift_lipschitz (hC : MeasurableSet C) (Q : Measure X) [IsProbabilityMeasure Q] :
    LipschitzWith 1 (meanLift (C:=C) Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,meanLift]
  have H (f : C →ᵇ ℝ) : Integrable (liftObservable C f) Q :=
    Integrable.of_bound (measurable_liftObservable hC f f.continuous.measurable).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun z=>liftObservable_band f z)
  rw [←integral_sub (H f) (H g)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae ((H f).sub (H g)).abs (integrable_const _)
    (Filter.Eventually.of_forall fun z=>liftObservable_difference f g z)).trans_eq ?_
  simp [integral_const]

theorem meanLift_continuous (hC : MeasurableSet C) (Q : Measure X) [IsProbabilityMeasure Q] :
    Continuous (meanLift (C:=C) Q) := (meanLift_lipschitz hC Q).continuous

theorem mapCluster_eq_of_tendsto {Y Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {l : Filter Y} {u : Y→Z} {g a : Z} (hc : MapClusterPt g l u) (ha : Tendsto u l (𝓝 a)) :
    g=a := by
  let L := 𝓝 g ⊓ Filter.map u l
  letI : NeBot L := hc
  have hg : Tendsto id L (𝓝 g) := by rw [tendsto_id']; exact inf_le_left
  have hA : Tendsto id L (𝓝 a) := by
    rw [tendsto_id']
    exact inf_le_right.trans ha
  exact tendsto_nhds_unique hg hA

end MultiplicativeConvolutions.ClockContinuousMeanFunctionals
