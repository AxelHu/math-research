import GaussianPins.FibreCost.Cover

/-! A measurable cost function for one covering set. We use the
closure of its image so no measurability of the covering set is required. -/
noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : X → Y} {d k : ℝ}

def slice (f : X → Y) (E : Set X) (y : Y) := E ∩ f ⁻¹' {y}

def charge (f : X → Y) (d : ℝ) (T : Set X) :=
  (closure (f '' T)).indicator (fun _ => ediam T^d)

omit [MetricSpace Y] in
lemma slice_diam (f : X → Y) (T : Set X) (y : Y) :
    ediam (slice f T y) ≤ ediam T := ediam_mono inter_subset_left

lemma charge_bound (f : X → Y) (hd : 0<d) (T : Set X) (y : Y) :
    ediam (slice f T y)^d ≤ charge f d T y := by
  by_cases h : y∈closure (f '' T)
  · rw [charge,Set.indicator_of_mem h]
    exact ENNReal.rpow_le_rpow (slice_diam _ _ _) hd.le
  have he : slice f T y=∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx,he⟩
    exact h (subset_closure ⟨x,hx,he⟩)
  rw [he,ediam_empty,ENNReal.zero_rpow_of_pos hd]
  exact zero_le _

variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

def Growth (ν : Measure Y) (k : ℝ) := ∀ A : Set Y, ν A ≤ ediam A^k

lemma charge_measurable (f : X → Y) (d : ℝ) (T : Set X) :
    Measurable (charge f d T) :=
  measurable_const.indicator isClosed_closure.measurableSet

lemma charge_integral (hf : LipschitzWith 1 f) (hd : 0<d) (hk : 0≤k)
    (hg : Growth ν k) (T : Set X) :
    (∫⁻ y, charge f d T y ∂ν)≤ediam T^(d+k) := by
  have he : ediam (closure (f '' T))≤ediam T := by
    rw [ediam_closure]
    simpa using hf.ediam_image_le T
  rw [charge,lintegral_indicator_const isClosed_closure.measurableSet,
    ENNReal.rpow_add_of_nonneg d k hd.le hk]
  exact mul_le_mul_of_nonneg_left ((hg _).trans (ENNReal.rpow_le_rpow he hk)) (zero_le _)

end FibreCost
