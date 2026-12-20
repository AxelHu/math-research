import SliceOscillations.Extrema.PaidBounds

/-! The shortfall of the coordinate sum controls arbitrary continuous
tests near the upper endpoint. Its absolute size controls the lower
endpoint. This estimates the two errors on the very same block. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Defect

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds Compensation Visits.LocalControl
open Averages.Maximal

variable {d : ℕ} {M C η : ℝ} {a : ℕ → ℝ} {v : Circle} {y : ℝ} {φ : Test d}

def gap (v : Circle) (a : ℕ → ℝ) (l : Fin d → ℕ) (s n : ℕ) :=
  WindowLaw.joint l SumTest.total - sample v a SumTest.total l s n

theorem upper (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (b : ∀ n, CountLaw.sample v y n ∈ Icc 0 M) (c : Continuous φ)
    (h : Modulus M C η φ) (u : 0 ≤ C) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      sample v (CountLaw.sample v y) φ l s n - WindowLaw.joint l φ <
        η + ε + C * gap v (CountLaw.sample v y) l s n := by
  have q : 0 ≤ M := (b 0).1.trans (b 0).2
  filter_upwards [Upper.all adm law (Compensation.continuous C M c)
    (Compensation.increasing c u q) p] with n f l s
  unfold gap
  linarith [PaidBounds.observed b v c h l s n,PaidBounds.predicted b law c h l,f l s]

theorem small (b : ∀ n, a n ∈ Icc 0 M) (v : Circle)
    (h : Modulus M C η φ) (u : 0 ≤ C) (l : Fin d → ℕ) (s : ℕ) {n : ℕ} (p : 0 < n) :
    |sample v a φ l s n - sample v 0 φ l s n| ≤ η + C * sample v a SumTest.total l s n := by
  let w := fun i => Windows.read l (WindowLaw.directions v) a (i+s)
  let z := fun i => Windows.read l (WindowLaw.directions v) 0 (i+s)
  have hw (i : ℕ) : w i ∈ box d M := ⟨mem_univ _,fun _ _ => b _⟩
  have hz (i : ℕ) : z i ∈ box d M := ⟨mem_univ _,fun _ _ => ⟨le_rfl,(b 0).1.trans (b 0).2⟩⟩
  have g (i : ℕ) : dist (w i) (z i) ≤ SumTest.total (w i) := by
    rw [dist_comm]
    have r := Compensation.distance (WindowLaw.directions v (i+s)) (x := (0:Fin d → ℝ))
      (y := fun j => a (i+s+l j)) (fun _ => (b _).1)
    simpa only [w,z,Windows.read,SumTest.total,Pi.zero_apply,Finset.sum_const_zero,sub_zero] using r
  have t (i : ℕ) : |φ (w i)-φ (z i)| ≤ η + C * SumTest.total (w i) :=
    (h _ (hw i) _ (hz i)).trans (add_le_add_right (mul_le_mul_of_nonneg_left (g i) u) _)
  exact (AverageBound.absolute (fun i => φ (w i)) (fun i => φ (z i)) n).trans
    (AverageBound.affine t p)

theorem both (adm : Admissible v y) (law : WindowLaw.Law v (CountLaw.sample v y))
    (b : ∀ n, CountLaw.sample v y n ∈ Icc 0 M) (c : Continuous φ)
    (h : Modulus M C η φ) (u : 0 ≤ C) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      |sample v (CountLaw.sample v y) φ l s n - WindowLaw.joint l φ| <
        η + ε + C * gap v (CountLaw.sample v y) l s n ∧
      |sample v (CountLaw.sample v y) φ l s n - Lower.flat φ| <
        η + ε + C * sample v (CountLaw.sample v y) SumTest.total l s n := by
  filter_upwards [upper adm law b c h u p,upper (φ := -φ) adm law b c.neg (negative h) u p,
    Lower.zero v c p,eventually_gt_atTop 0] with n a' f g q l s
  constructor
  · have t := f l s
    rw [PaidBounds.negative_observed,PaidBounds.negative_predicted] at t
    exact abs_lt.mpr ⟨by linarith,a' l s⟩
  apply lt_of_le_of_lt (abs_sub_le _ (sample v 0 φ l s n) _)
  linarith [small b v h u l s q,g l s]

end SliceOscillations.Extrema.Defect
