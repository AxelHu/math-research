import SliceOscillations.Extrema.Ramp

/-! A continuous test of joint exceedance is formed by adding the
coordinate deficits. This makes its angular error additive in the
number of coordinates, with no dependence on the lag tuple. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Intersections

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds

variable {d : ℕ}

def score (b : ℝ) (n : ℕ) (t : Fin d → ℝ) : Test d :=
  fun w => max 0 (1 - ∑ j, (1 - Ramp.value b n (t j) (w.2 j)))

def event (t : Fin d → ℝ) : Test d :=
  {w : Circle × (Fin d → ℝ) | ∀ j, t j < w.2 j}.indicator (fun _ => (1:ℝ))

theorem continuous (b : ℝ) (n : ℕ) (t : Fin d → ℝ) : Continuous (score b n t) :=
  continuous_const.max (continuous_const.sub (continuous_finset_sum _ fun j _ =>
    continuous_const.sub ((Ramp.continuous_value _ _ _).comp
      ((continuous_apply j).comp continuous_snd))))

theorem increasing (b : ℝ) (n : ℕ) (t : Fin d → ℝ) : Increasing (score b n t) := by
  intro _ x y _ h
  exact max_le_max le_rfl (sub_le_sub_left (Finset.sum_le_sum fun j _ =>
    sub_le_sub_left (Ramp.increasing _ n (t j) (h j)) _) _)

theorem deficits (b : ℝ) (n : ℕ) (t : Fin d → ℝ) (w : Circle × (Fin d → ℝ)) (j : Fin d) :
    0 ≤ 1 - Ramp.value b n (t j) (w.2 j) :=
  sub_nonneg.mpr (Ramp.bound _).2

theorem bound (b : ℝ) (n : ℕ) (t : Fin d → ℝ) (w : Circle × (Fin d → ℝ)) :
    score b n t w ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _
    (Finset.sum_nonneg fun j _ => deficits b n t w j))⟩

theorem event_bound (t : Fin d → ℝ) (w : Circle × (Fin d → ℝ)) :
    event t w ∈ Icc 0 1 := by
  unfold event
  rw [Set.indicator]
  split <;> simp

theorem sandwich (n : ℕ) (t : Fin d → ℝ) (w : Circle × (Fin d → ℝ)) :
    score 0 n t w ≤ event t w ∧ event t w ≤ score 1 n t w := by
  by_cases h : ∀ j, t j < w.2 j
  · rw [event,Set.indicator_of_mem
      (show w ∈ {v : Circle × (Fin d → ℝ) | ∀ j, t j < v.2 j} from h)]
    have a (j : Fin d) := Ramp.upper (h j).le n
    refine ⟨(bound _ _ _ _).2,?_⟩
    simp [score,a]
  rw [event,Set.indicator_of_notMem
    (show w ∉ {v : Circle × (Fin d → ℝ) | ∀ j, t j < v.2 j} from h)]
  refine ⟨max_le le_rfl (sub_nonpos.mpr ?_),(bound _ _ _ _).1⟩
  push Not at h
  obtain ⟨j,p⟩ := h
  have r := Finset.single_le_sum (f := fun i => 1 - Ramp.value 0 n (t i) (w.2 i))
    (fun i _ => deficits 0 n t w i) (Finset.mem_univ j)
  simpa only [Ramp.lower p,sub_zero] using r

theorem error (n : ℕ) (t : Fin d → ℝ) (w : Circle × (Fin d → ℝ)) :
    score 1 n t w - score 0 n t w ≤ ∑ j, Ramp.gap n (t j) (w.2 j) := by
  have nn := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => (Ramp.gap_bound n (t j) (w.2 j)).1)
  rw [sub_le_iff_le_add]
  unfold score
  apply max_le (add_nonneg nn (le_max_left _ _))
  apply le_trans _ (add_le_add_right (le_max_right _ _) _)
  unfold Ramp.gap
  simp only [Finset.sum_sub_distrib]
  linarith

end SliceOscillations.Extrema.Intersections
