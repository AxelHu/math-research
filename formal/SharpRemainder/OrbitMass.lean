import SharpRemainder.OneStep
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Explicit decay of the sum of the nonleader masses. -/

noncomputable section
namespace SharpRemainder.Law.State

open Filter Topology

variable (x : State)

def run : ℕ → State
  | 0 => x
  | n+1 => (run n).evolve

theorem next_small : x.evolve.b ≤ x.b - x.b^2 := by
  rw [next_b]
  have hp : (x.b-x.a)*x.b ≤ 2*x.e := le_two_pair x.ha.le x.hz x.atoms
  linarith

theorem b_lt : x.b < 1 := sub_pos.mp x.lam_pos

theorem rate_bound (n : ℕ) : (x.run n).b * (n+1 : ℝ) ≤ 1 := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, mul_one, run] using x.b_lt.le
  | succ n ih =>
    rw [run, Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ) + 1 + 1 := by positivity
    have hh := mul_le_mul_of_nonneg_right (x.run n).next_small hn
    rcases le_total ((x.run n).b * (n+1+1 : ℝ)) 1 with h|h
    · linarith [mul_nonneg (sq_nonneg (x.run n).b) hn]
    · linarith [mul_le_mul_of_nonneg_left h (x.run n).b_nn]

theorem mass_rate (n : ℕ) : (x.run n).b ≤ 1/(n+1 : ℝ) :=
  (le_div_iff₀ (by positivity : 0 < (n+1 : ℝ))).mpr (x.rate_bound n)

theorem vanishing : Tendsto (fun n => (x.run n).b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (x.run n).b_nn) x.mass_rate

end SharpRemainder.Law.State
