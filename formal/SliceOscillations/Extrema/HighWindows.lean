import SliceOscillations.Extrema.Margins

/-! The upper frequency of joint exceedances is bounded by the angular
mass, uniformly over unrestricted starts and lags. At fixed lags the
prefix frequency converges to this same mass. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.HighWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Intersections AngularEvents Orbit Orbit.ContinuousWindows
open TestBounds Visits.LocalControl

variable {d : ℕ} {t : Fin d → ℝ} {v : Circle} {y : ℝ} {a : ℕ → ℝ}

theorem squeeze (v : Circle) (a : ℕ → ℝ) (j : ℕ) (t : Fin d → ℝ)
    (l : Fin d → ℕ) (s n : ℕ) :
    sample v a (score 0 j t) l s n ≤ sample v a (event t) l s n ∧
      sample v a (event t) l s n ≤ sample v a (score 1 j t) l s n := by
  have f (i : ℕ) := sandwich j t (Windows.read l (WindowLaw.directions v) a (i+s))
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (f i).1)) (by positivity),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (f i).2)) (by positivity)⟩

theorem origin_limit (law : WindowLaw.Law v a) (h : ∀ j, Ramp.regular (t j)) (l : Fin d → ℕ) :
    Tendsto (Averages.Maximal.avg (trace v a (event t) l)) atTop (𝓝 (mass l t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b p
    obtain ⟨j,q⟩ := Margins.choose h (sub_pos.mpr p)
    have m : b < WindowLaw.joint l (score 0 j t) := by linarith [(q l).1]
    filter_upwards [(origin law (Intersections.continuous 0 j t) l).eventually
      (lt_mem_nhds m)] with n z
    exact lt_of_lt_of_le z (squeeze v a j t l 0 n).1
  intro b p
  obtain ⟨j,q⟩ := Margins.choose h (sub_pos.mpr p)
  have m : WindowLaw.joint l (score 1 j t) < b := by linarith [(q l).2]
  filter_upwards [(origin law (Intersections.continuous 1 j t) l).eventually
    (gt_mem_nhds m)] with n z
  exact lt_of_le_of_lt (squeeze v a j t l 0 n).2 z

theorem upper (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (h : ∀ j, Ramp.regular (t j)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      sample v (CountLaw.sample v y) (event t) l s n < mass l t + ε := by
  obtain ⟨j,q⟩ := Margins.choose h (half_pos p)
  filter_upwards [Upper.all adm law (Intersections.continuous 1 j t) (increasing _ _ _)
    (half_pos p)] with n z l s
  apply lt_of_le_of_lt (squeeze _ _ j _ _ _ _).2
  linarith [z l s,(q l).2]

end SliceOscillations.Extrema.HighWindows
