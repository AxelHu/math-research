import CutOverlaps.HistoryPosteriorAverage

/-! A bound summable over every chain of refinements. The size and
law of the experiment can change at each step. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

open DistinctPressure Filter Topology

variable {M a L ε γ : ℝ} {n : ℕ}

theorem cumulative [Nonempty X] (p : X → ℝ)
    (v : ℕ → X → V) (compress : ℕ → V → V)
    (chain : ∀ i x, v i x = compress i (v (i+1) x))
    (R : ℕ → ℝ) (N : ℕ) (wide : 1 ≤ M)
    (card : (Fintype.card X:ℝ) ≤ M^n) (pos : 0 < L)
    (nn : ∀ i < N, 0 ≤ R i)
    (step : ∀ i < N, conditional p (v i) (v (i+1)) ≤
      factor M n (Pressure.bits M+2) L * R i + slack (Pressure.bits M+2) n) :
    entropy p (v N) - entropy p (v 0) ≤
      factor M n (Pressure.bits M+2) L * (∑ i ∈ range N, R i) + 2*tolerance (2*n) := by
  have base := Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one wide)
  have positive := factor_positive wide (show 0 ≤ Pressure.bits M+2 by positivity) pos n
  have le := sum_refinements p v compress chain (fun i => factor M n (Pressure.bits M+2) L * R i)
    (slack_nonnegative (Pressure.bits M+2) n) N
    (fun i hi => mul_nonneg positive.le (nn i hi)) step
  rw [←mul_sum] at le
  exact le.trans (add_le_add_right (slack_total (zero_lt_one.trans_le wide) card) _)

theorem proportional (wide : 1 ≤ M) (nn : 0 ≤ a)
    (hg : 0 < γ) (pe : 0 < ε) (hn : 0 < n) {l : ℕ} (length : ε*n ≤ l) :
    factor M n a (γ*l) ≤ 1+(a+Pressure.bits M)/(γ*ε) := by
  have base := Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one wide)
  unfold factor
  apply add_le_add_right
  have paid : 0 < γ*(ε*n) := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) paid
    (mul_le_mul_of_nonneg_left length hg.le)).trans_eq ?_
  rw [←mul_assoc,mul_div_mul_right _ _ (Nat.cast_pos.mpr hn).ne']

theorem long_guards (M a : ℝ) (γ : ℝ) (l : ℕ → ℕ)
    (fast : Tendsto (fun n : ℕ => (n:ℝ)/l n) atTop (𝓝 0)) :
    Tendsto (fun n => factor M n a (γ*l n)) atTop (𝓝 1) := by
  have e (n : ℕ) : factor M n a (γ*l n) =
      1+((a+Pressure.bits M)/γ)*((n:ℝ)/l n) := by
    rw [factor,div_mul_div_comm]
  simp_rw [e]
  simpa only [mul_zero,add_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).add (fast.const_mul ((a+Pressure.bits M)/γ))

end CutOverlaps.History.Posterior
