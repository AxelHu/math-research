import CutOverlaps.HistoryPosteriorShort
import CutOverlaps.TestBits
import CutOverlaps.TestScale

/-! Exact slack for each refinement, the independent atom correction,
and a level-independent total budget. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

open DistinctPressure

variable {b a L M : ℝ} {n : ℕ}

theorem slack_nonnegative (a : ℝ) (n : ℕ) : 0 ≤ slack a n :=
  Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one
    (le_add_of_nonneg_right (tolerance_pos _).le))

theorem factor_positive (wide : 1 ≤ M) (nn : 0 ≤ a) (pos : 0 < L) (n : ℕ) :
    0 < factor M n a L := by
  have le := Pressure.bits_one.symm.le.trans (Pressure.bits_le zero_lt_one wide)
  unfold factor
  positivity

theorem slack_le (a : ℝ) (n : ℕ) : slack a n ≤ 2*tolerance (a*n) := by
  have pos := tolerance_pos (a*n)
  have h := log_le_sub_one_of_pos (add_pos zero_lt_one pos)
  apply (div_le_iff₀ log_two).mpr
  linarith only [h,mul_le_mul_of_nonneg_left Decision.half_le_log pos.le]

theorem slack_atom (b : ℝ) (hn : 1 ≤ n) :
    slack (b+2) n ≤ tolerance n * tolerance (b*n) := by
  have small : 2*tolerance n ≤ 1 := by
    have h := tolerance_anti (Nat.cast_le.mpr hn : (1:ℕ) ≤ (n:ℝ))
    rw [tolerance_nat 1] at h
    linarith only [h]
  refine (slack_le _ _).trans ?_
  rw [show (b+2)*n = n+(n+b*n) from by ring,Grid.tolerance_add,Grid.tolerance_add,
    ←mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (tolerance_pos _).le (tolerance_pos _).le) small

theorem slack_total {d : ℕ} (pos : 0 < M) (card : (d:ℝ) ≤ M^n) :
    ((d:ℝ)-1) * slack (Pressure.bits M+2) n ≤ 2*tolerance (2*n) := by
  calc
    _ ≤ M^n * slack (Pressure.bits M+2) n :=
      mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans card)
        (slack_nonnegative _ _)
    _ ≤ M^n * (2*tolerance ((Pressure.bits M+2)*n)) :=
      mul_le_mul_of_nonneg_left (slack_le _ _) (pow_nonneg pos.le _)
    _ = _ := by
      rw [mul_left_comm,add_comm (Pressure.bits M),discount pos]

end CutOverlaps.History.Posterior
