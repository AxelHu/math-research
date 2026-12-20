import SliceOscillations.Extrema.Compensation

/-! The same additive error controls the empirical and angular
comparisons with the increasing majorant. Fixed-lag limits suffice,
so all short-window upper estimates retain uniformity in the lags. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.PaidBounds

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds Compensation Averages.Maximal

variable {d : ℕ} {M C η : ℝ} {a : ℕ → ℝ} {v : Circle} {φ : Test d}

theorem average {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (n : ℕ) : avg f n ≤ avg g n :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem affine (f g : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    avg (fun i => f i + C*g i) n = avg f n + C*avg g n := by
  rw [avg,avg,avg,Finset.sum_add_distrib,← Finset.mul_sum,mul_add,mul_left_comm _ C]

theorem constant (f : ℕ → ℝ) (η : ℝ) {n : ℕ} (p : 0 < n) :
    avg (fun i => f i + η) n = avg f n + η := by
  rw [avg,avg,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_add,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem observed (b : ∀ n, a n ∈ Icc 0 M) (v : Circle)
    (c : Continuous φ) (h : Modulus M C η φ) (l : Fin d → ℕ) (s n : ℕ) :
    sample v a φ l s n + C * sample v a SumTest.total l s n ≤ sample v a (paid φ C M) l s n := by
  let w := fun i => Windows.read l (WindowLaw.directions v) a (i+s)
  have u (i : ℕ) : w i ∈ box d M := ⟨mem_univ _,fun _ _ => b _⟩
  have t := average (fun i => (Compensation.sandwich c h (u i)).1) n
  rw [affine] at t
  exact t

theorem predicted (b : ∀ n, a n ∈ Icc 0 M) (law : WindowLaw.Law v a)
    (c : Continuous φ) (h : Modulus M C η φ) (l : Fin d → ℕ) :
    WindowLaw.joint l (paid φ C M) ≤ WindowLaw.joint l φ + C * WindowLaw.joint l SumTest.total + η := by
  refine le_of_tendsto_of_tendsto (origin law (Compensation.continuous C M c) l)
    (((origin law c l).add ((origin law SumTest.continuous l).const_mul C)).add_const η) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  let w := fun i => Windows.read l (WindowLaw.directions v) a (i+0)
  have u (i : ℕ) : w i ∈ box d M := ⟨mem_univ _,fun _ _ => b _⟩
  have t := average (fun i => (Compensation.sandwich c h (u i)).2) n
  rw [constant _ _ p,affine] at t
  exact t

theorem negative_observed (v : Circle) (a : ℕ → ℝ) (φ : Test d)
    (l : Fin d → ℕ) (s n : ℕ) :
    sample v a (-φ) l s n = -sample v a φ l s n := by
  simp only [sample,avg,Pi.neg_apply,Finset.sum_neg_distrib,mul_neg]

theorem negative_predicted (φ : Test d) (l : Fin d → ℕ) :
    WindowLaw.joint l (-φ) = -WindowLaw.joint l φ := by
  simp only [WindowLaw.joint,ErgodicMean.mean,Pi.neg_apply,integral_neg,neg_div]

end SliceOscillations.Extrema.PaidBounds
