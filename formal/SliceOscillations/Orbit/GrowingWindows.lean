import SliceOscillations.Orbit.WindowError

/-! Window laws hold uniformly for moving starts and lags on every
fixed linear scale. No rate in the scale factor is assumed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.GrowingWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution ContinuousWindows

def Law (v : Circle) (a : ℕ → ℝ) : Prop :=
  ∀ (d : ℕ) (φ : Test d), Continuous φ → ∀ (A : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), (∀ j, s+l j ≤ A*n) →
      |sample v a φ l s n - WindowLaw.joint l φ| < ε

theorem from_joint {a : ℕ → ℝ} {v : Circle} {M : ℝ} (h : ∀ n, a n ∈ Icc 0 M)
    (law : WindowLaw.Law v a) : Law v a := by
  obtain ⟨x,rfl⟩ := e.surjective v
  intro d φ c A ε p
  obtain ⟨g,u⟩ := WindowError.approximation h law c (A+1) (half_pos p)
  have b (l : Fin d → ℕ) : |WindowLaw.joint l φ - expected g φ l| ≤ ε/2 := by
    apply le_of_tendsto (((law d l φ c).sub_const (expected g φ l)).abs)
    have t : ∀ᶠ n in atTop, ∀ j : Fin d, 0+l j ≤ (A+1)*n := by
      filter_upwards [eventually_ge_atTop (Finset.univ.sup l)] with n hn j
      rw [zero_add]
      exact le_trans (le_trans (Finset.le_sup (f := l) (Finset.mem_univ j)) hn)
        (Nat.le_mul_of_pos_left n (Nat.succ_pos A))
    filter_upwards [u,t] with n a' q
    exact (a' l 0 q).le
  filter_upwards [u] with n t l s limits
  have z := t l s fun j => (limits j).trans (Nat.mul_le_mul_right n (Nat.le_succ A))
  have r := b l
  rw [abs_sub_comm] at r
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_lt_of_le z r).trans_eq (add_halves ε))

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    Law (Circle.exp θ) (CountLaw.sample (Circle.exp θ) y) := by
  filter_upwards [Process.all,Transfer.Period.all] with θ law bound
  filter_upwards [law,ae_restrict_of_ae bound] with y v b
  obtain ⟨_,u,_⟩ := CountLaw.bounded v.1 b
  exact from_joint u v.2

end SliceOscillations.Orbit.GrowingWindows
