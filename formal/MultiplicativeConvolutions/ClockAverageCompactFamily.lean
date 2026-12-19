import MultiplicativeConvolutions.ClockAverageEquicontinuity
import MultiplicativeConvolutions.ClockAverageStationaryMean
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compactness of the actual uniformly equicontinuous Cesàro family
in the supremum norm on the compact admissible clock space. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockAverageCompactFamily

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.ClockAverageEquicontinuity
open MultiplicativeConvolutions.ClockAverageStationaryMean
open scoped Classical BoundedContinuousFunction
variable {I : Type*} [Fintype I] {n : I→ℕ}
variable (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
  (hA : ∀ i j,a≤clockDuration (s i) j) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
  (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
  (f : clockGroup s→ℝ) (hf : Continuous f) (h0 : ∀ z,0≤f z)
  (M : ℝ) (hM : 0≤M) (hF : ∀ z,f z≤M)

def avgFamily (T : ℝ) : (clockStateSpace s B) →ᵇ ℝ := by
  let F (v : clockStateSpace s B) := averageReal s ha hA μ (max 1 T) f v.val
  have hT : 1≤max 1 T := le_max_left _ _
  have hAbs (y : clockGroup s) : |f y|≤M := by simpa only [abs_of_nonneg (h0 y)] using hF y
  refine BoundedContinuousFunction.ofNormedAddCommGroup F ?_ M ?_
  · rw [continuous_iff_continuousAt]
    intro v
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have H := average_equicontinuity_on_clockSpace s hs ha hA μ B hB f hf hM hAbs v.val v.property hε
    have h : Tendsto (Subtype.val : (clockStateSpace s B)→clockGroup s) (𝓝 v)
        (𝓝[clockStateSpace s B] v.val) := (map_nhds_subtype_val v).le
    filter_upwards [h.eventually H] with w hw
    exact (by simpa only [Real.dist_eq,abs_sub_comm,F] using hw (max 1 T) hT)
  · intro v
    have H := averageReal_in_band s ha hA μ hs (zero_lt_one.trans_le hT) v.val f hf.measurable h0 hM hF
    change |averageReal s ha hA μ (max 1 T) f v.val|≤M
    simpa only [abs_of_nonneg H.1] using H.2

theorem avgFamily_apply (T : ℝ) (v : clockStateSpace s B) :
    avgFamily s hs ha hA μ B hB f hf h0 M hM hF T v=averageReal s ha hA μ (max 1 T) f v.val := rfl

theorem avgFamily_compactClosure :
    IsCompact (closure (Set.range (avgFamily s hs ha hA μ B hB f hf h0 M hM hF))) := by
  let A := Set.range (avgFamily s hs ha hA μ B hB f hf h0 M hM hF)
  letI : CompactSpace (clockStateSpace s B) := isCompact_iff_compactSpace.mp (isCompact_stateSpace s B)
  apply BoundedContinuousFunction.arzela_ascoli (Set.Icc (0:ℝ) M) isCompact_Icc A
  · intro g v hg
    obtain ⟨T,rfl⟩ := hg
    rw [avgFamily_apply]
    exact averageReal_in_band s ha hA μ hs (zero_lt_one.trans_le (le_max_left _ _)) v.val
      f hf.measurable h0 hM hF
  · intro v
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hAbs (y : clockGroup s) : |f y|≤M := by simpa only [abs_of_nonneg (h0 y)] using hF y
    have H := average_equicontinuity_on_clockSpace s hs ha hA μ B hB f hf hM hAbs v.val v.property hε
    have h : Tendsto (Subtype.val : (clockStateSpace s B)→clockGroup s) (𝓝 v)
        (𝓝[clockStateSpace s B] v.val) := (map_nhds_subtype_val v).le
    filter_upwards [h.eventually H] with w hw g
    obtain ⟨T,hT⟩ := g.property
    rw [←hT,Real.dist_eq,avgFamily_apply,avgFamily_apply]
    exact hw (max 1 T) (le_max_left _ _)

end MultiplicativeConvolutions.ClockAverageCompactFamily
