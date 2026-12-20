import SliceOscillations.Distribution.ErgodicMean
import SliceOscillations.Distribution.AverageBound
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! One full set suffices for every continuous real test of a fixed
compact-valued measurable observation. The exceptional set is chosen
using a countable dense set in the space of continuous functions. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Empirical

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open ErgodicMean TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {F : X → Y}

theorem integrable_test (m : Measurable F) (f : C(Y,ℝ)) :
    Integrable (f ∘ F) μ := by
  refine (integrable_const ‖f‖).mono' (f.continuous.measurable.comp m).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => f.norm_coe_le_norm (F x)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem estimate (f g : C(Y,ℝ)) (y : Y) : |f y - g y| ≤ dist f g := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist y

variable [NeZero μ]

theorem close (m : Measurable F) (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (f g : C(Y,ℝ)) : |mean μ (f ∘ F) - mean μ (g ∘ F)| ≤ dist f g := by
  rw [mean,mean,← sub_div,abs_div,abs_of_pos measureReal_univ_pos,
    ← integral_sub (integrable_test m _) (integrable_test m _),div_le_iff₀ measureReal_univ_pos,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun x => ?_
  simpa only [Real.norm_eq_abs,comp_apply] using estimate f g (F x)

theorem regular (er : Ergodic T μ) (m : Measurable F) :
    ∀ᵐ x ∂μ, ∀ f : C(Y,ℝ), Tendsto (means T (f ∘ F) x) atTop (𝓝 (mean μ (f ∘ F))) := by
  let d := denseSeq C(Y,ℝ)
  have many : ∀ᵐ x ∂μ, ∀ k : ℕ,
      Tendsto (means T (d k ∘ F) x) atTop (𝓝 (mean μ (d k ∘ F))) :=
    ae_all_iff.mpr fun k => ErgodicMean.integrable er (integrable_test m (d k))
  filter_upwards [many] with x hx f
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨_,⟨k,rfl⟩,near⟩ := Metric.mem_closure_iff.mp
    ((show DenseRange d from denseRange_denseSeq _) f) (ε/3) (by positivity)
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp (hx k) (ε/3)
    (by positivity)] with n hn h
  have left : |means T (f ∘ F) x n - means T (d k ∘ F) x n| ≤ dist f (d k) :=
    AverageBound.uniform (fun j => estimate f (d k) (F (T^[j] x))) hn
  have right := close m μ f (d k)
  rw [Real.dist_eq] at h ⊢
  rw [abs_lt]
  constructor <;> linarith [(abs_le.mp left).1,(abs_le.mp left).2,(abs_le.mp right).1,
    (abs_le.mp right).2,(abs_lt.mp h).1,(abs_lt.mp h).2]

end SliceOscillations.Distribution.Empirical
