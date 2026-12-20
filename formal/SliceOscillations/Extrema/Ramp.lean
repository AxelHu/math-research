import SliceOscillations.Extrema.Range

/-! Continuous increasing bounds for a one-dimensional threshold.
At every non-atomic level their angular difference tends to zero. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Ramp

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution

def clip (x : ℝ) := min 1 (max 0 x)

theorem continuous : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

theorem mono : Monotone clip := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem bound (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem off {x : ℝ} (p : x ≤ 0) : clip x = 0 := by
  rw [clip,max_eq_left p,min_eq_right zero_le_one]

theorem saturated {x : ℝ} (p : 1 ≤ x) : clip x = 1 := min_eq_left (p.trans (le_max_right _ _))

def value (b : ℝ) (n : ℕ) (t x : ℝ) := clip (b+(n:ℝ)*(x-t))

theorem continuous_value (b : ℝ) (n : ℕ) (t : ℝ) : Continuous (value b n t) :=
  continuous.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))

theorem increasing (b : ℝ) (n : ℕ) (t : ℝ) : Monotone (value b n t) :=
  fun _ _ h => mono (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by positivity)) _)

theorem lower {t x : ℝ} (p : x ≤ t) (n : ℕ) : value 0 n t x = 0 := by
  rw [value,zero_add]
  exact off (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr p))

theorem upper {t x : ℝ} (p : t ≤ x) (n : ℕ) : value 1 n t x = 1 :=
  saturated (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr p)))

def gap (n : ℕ) (t x : ℝ) := value 1 n t x - value 0 n t x

theorem continuous_gap (n : ℕ) (t : ℝ) : Continuous (gap n t) :=
  (continuous_value _ _ _).sub (continuous_value _ _ _)

theorem gap_bound (n : ℕ) (t x : ℝ) : gap n t x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (mono (add_le_add_left zero_le_one _)),
    (sub_le_self _ (bound _).1).trans (bound _).2⟩

theorem outside {t x : ℝ} (h : x ≠ t) : ∀ᶠ n in atTop, gap n t x = 0 := by
  rcases h.lt_or_gt with p|p
  · obtain ⟨m,q⟩ := exists_nat_gt (1/(t-x))
    filter_upwards [eventually_ge_atTop m] with n a
    have g := (div_lt_iff₀ (sub_pos.mpr p)).mp (q.trans_le (show (m:ℝ) ≤ n by exact_mod_cast a))
    rw [gap,lower p.le,value,off (by linarith),sub_zero]
  obtain ⟨m,q⟩ := exists_nat_gt (1/(x-t))
  filter_upwards [eventually_ge_atTop m] with n a
  have g := (div_lt_iff₀ (sub_pos.mpr p)).mp (q.trans_le (show (m:ℝ) ≤ n by exact_mod_cast a))
  rw [gap,upper p.le,value,zero_add,saturated g.le,sub_self]

def regular (t : ℝ) : Prop := ∀ᵐ x : Torus, Angles.phase x ≠ t

def mean (n : ℕ) (t : ℝ) := ∫ x : Torus, gap n t (Angles.phase x)

theorem small {t : ℝ} (p : regular t) : Tendsto (fun n => mean n t) atTop (𝓝 0) := by
  have q : Tendsto (fun n => mean n t) atTop (𝓝 (∫ _x : Torus, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · exact fun n => ((continuous_gap n t).measurable.comp Angles.phase_meas).aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (gap_bound _ _ _).1]
      exact (gap_bound _ _ _).2
    filter_upwards [p] with x h
    exact tendsto_const_nhds.congr' ((outside h).mono fun _ a => a.symm)
  rwa [integral_zero] at q

end SliceOscillations.Extrema.Ramp
