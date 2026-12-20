import SliceOscillations.Orbit

/-! Any threshold below the essential maximum is crossed with
a uniform positive frequency. The lower bound is independent of the observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.HighCounts

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal Statistics

def ramp (δ t : ℝ) := min 1 (max 0 (t - δ))

theorem continuous (δ : ℝ) : Continuous (ramp δ) :=
  continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))

theorem positive {δ : ℝ} (p : δ < topLength) : 0 < Angles.value (ramp δ) := by
  let f := fun z => ramp δ (Angles.phase z)
  have b (z : Torus) : 0 ≤ f z := le_min zero_le_one (le_max_left _ _)
  have int : Integrable f volume :=
    Integrable.of_bound ((continuous δ).measurable.comp Angles.phase_meas).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (b z)]; exact min_le_left _ _)
  apply div_pos _ measureReal_univ_pos
  refine (integral_nonneg b).lt_of_ne ?_
  intro e
  apply p.not_ge
  apply cap_le
  filter_upwards [(integral_eq_zero_iff_of_nonneg b int).mp e.symm] with z h
  by_contra! r
  have t : 0 < f z := lt_min one_pos (lt_max_of_lt_right (sub_pos.mpr r))
  exact t.ne' h

def charge (a : ℕ → ℝ) (δ : ℝ) :=
  {k | δ < a k}.indicator (fun _ => (1:ℝ))

def frequency (a : ℕ → ℝ) (δ : ℝ) (s : ℕ) := avg (fun i => charge a δ (i+s))

theorem lower (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ramp δ (a k) ≤ charge a δ k := by
  by_cases p : δ < a k
  · rw [charge,indicator_of_mem (show k ∈ {j | δ < a j} from p)]
    exact min_le_left _ _
  rw [charge,indicator_of_notMem (show k ∉ {j | δ < a j} from p)]
  exact le_trans (min_le_right _ _) (max_le le_rfl (sub_nonpos.mpr (le_of_not_gt p)))

theorem all {δ : ℝ} (p : δ < topLength) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {a : ℕ → ℝ}, GrowingWindows.Law v a →
      ∀ A : ℕ, ∀ᶠ n in atTop, ∀ s ≤ A*n, c < frequency a δ s n := by
  have q := half_pos (positive p)
  refine ⟨_,q,fun {v a} h A => ?_⟩
  let φ := fun z : Circle × (Fin 1 → ℝ) => ramp δ (z.2 0)
  have b : Continuous φ := (continuous δ).comp ((continuous_apply 0).comp continuous_snd)
  filter_upwards [h 1 φ b A _ q] with n t s u
  have r := t (fun _ => 0) s (fun _ => u)
  have eq : WindowLaw.joint (fun _ => 0) φ = Angles.value (ramp δ) := by
    simp only [WindowLaw.joint,φ,spin,pow_zero,mul_one]
    rfl
  rw [eq] at r
  have z : Angles.value (ramp δ) / 2 < ContinuousWindows.sample v a φ
      (fun _ => 0) s n := by
    linarith [(abs_lt.mp r).1]
  apply lt_of_lt_of_le z
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => lower a δ (i+s))) (by positivity)

end SliceOscillations.Visits.HighCounts
