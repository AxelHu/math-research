import ConditionalPowers.FibreMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! On a singular line factor only a lower local dimension bound
is needed. The other bound follows from differentiation. -/

noncomputable section
namespace ConditionalPowers.SharpNullSlope
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open FibreMeasure

variable (σ : Measure ℝ) [IsFiniteMeasure σ]

/-- At almost every point of a singular finite measure, the mass of an
open ball eventually dominates its radius. There is no uniform scale. -/
theorem eventual_mass (hs : volume ⟂ₘ σ) :
    ∀ᵐ z ∂σ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ σ.real (ball z r) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume σ,
      hs.rnDeriv_ae_eq_zero] with z hz hzero
  change volume.rnDeriv σ z = 0 at hzero
  rw [hzero] at hz
  obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hz.eventually_lt_const (zero_lt_one : (0 : ℝ≥0∞) < 1))
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ : Iio δ ∈ 𝓝 (0 : ℝ)).filter_mono nhdsWithin_le_nhds] with r hr hu
  have rp : 0 < r := hr
  have ru : r < δ := hu
  have hrat : volume (closedBall z (r/2)) / σ (closedBall z (r/2)) < 1 :=
    small (show r/2 ∈ Ioo 0 δ from ⟨half_pos rp,(half_lt_self rp).trans ru⟩)
  have h : volume (closedBall z (r/2)) ≤ σ (closedBall z (r/2)) := by
    simpa using (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top)
      (Or.inr one_ne_zero)).mp hrat.le
  have hle := h.trans (measure_mono (closedBall_subset_ball (half_lt_self rp)))
  have he := ENNReal.toReal_mono (measure_ne_top _ _) hle
  simpa only [← measureReal_def,Real.volume_real_closedBall (half_pos rp).le,
    show 2*(r/2)=r by ring] using he

omit [IsFiniteMeasure σ] in
def Lower : Prop :=
  ∀ᵐ z ∂σ, ∀ b < (1 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, b < localSlope σ z r

/-- The lower local estimate is the entire remaining scalar hypothesis
for an exact-dimensional singular law of full line dimension. -/
theorem exact_iff (hs : volume ⟂ₘ σ) : exactLocal σ 1 ↔ Lower σ := by
  constructor
  · intro h
    exact h.mono fun _ hz _ hb => hz.eventually_const_lt hb
  intro h
  filter_upwards [h,eventual_mass σ hs] with z hl hu
  refine tendsto_order.mpr ⟨hl,?_⟩
  intro b hb
  filter_upwards [hu,self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one : Iio (1 : ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds]
    with r hm hr hr'
  have hp : 0 < r := hr
  have h1 : r < 1 := hr'
  apply lt_of_le_of_lt _ hb
  rw [localSlope,div_le_iff_of_neg (Real.log_neg hp h1),one_mul]
  exact Real.log_le_log hp hm

end ConditionalPowers.SharpNullSlope
