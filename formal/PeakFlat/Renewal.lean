import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lagged telescope for the renewal equation. States evolve by
permutations at the letter epochs, not necessarily at individual ticks. -/

namespace PeakFlat

open Finset
variable {I K : Type*} [Fintype I] [Fintype K]

theorem variance (p : I → ℝ) (z : I → ℂ) (w : ℂ) (hp : ∑ i, p i = 1)
    (hw : ∑ i, (p i : ℂ)*z i = w) :
    ∑ i, p i*‖z i - w‖^2 = (∑ i, p i*‖z i‖^2) - ‖w‖^2 := by
  have hr : ∑ i, p i*(z i).re = w.re := by
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul,sub_zero] using congrArg Complex.re hw
  have hi : ∑ i, p i*(z i).im = w.im := by
    simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul,add_zero] using congrArg Complex.im hw
  calc
    _ = (∑ i, p i*‖z i‖^2) + (∑ i, p i)*‖w‖^2 -
        2*((∑ i, p i*(z i).re)*w.re+(∑ i, p i*(z i).im)*w.im) := by
      simp only [sum_mul,← sum_add_distrib,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      ring
    _ = _ := by rw [hr,hi,hp,Complex.sq_norm w,Complex.normSq_apply];ring

theorem lag (E : ℤ → ℝ) (C : ℝ) (lo : ∀ n, 0 ≤ E n)
    (hi : ∀ n, E n ≤ C) (N d : ℕ) :
    (∑ n ∈ range N, E ((n:ℤ)-d)) ≤
      (∑ n ∈ range N, E n) + (d:ℝ)*C := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : (∑ n ∈ range N, E ((n:ℤ)-(d+1:ℕ))) +
        E ((N:ℤ)-d-1) =
        (∑ n ∈ range N, E ((n:ℤ)-d)) + E (-(d:ℤ)-1) := by
      simp only [Nat.cast_add,Nat.cast_one,← sub_sub]
      rw [← sum_range_succ, sum_range_succ']
      congr 1
      · refine sum_congr rfl fun n _ => ?_
        push_cast
        congr 1
        ring
      · simp
    push_cast at step ⊢
    linarith only [step,ih,hi (-(d:ℤ)-1),lo ((N:ℤ)-d-1)]

theorem renewal (p : I → ℝ) (d : I → ℕ) (R : I → Equiv.Perm K)
    (z : ℤ → K → ℂ) (a : ℤ → K → I → ℂ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hz : ∀ n k, ‖z n k‖ ≤ 1) (ha : ∀ n k i, ‖a n k i‖ = 1)
    (hr : ∀ n k, ∑ i, (p i : ℂ)*(a n k i*z (n-d i) (R i k)) = z n k) (N : ℕ) :
    (∑ n ∈ range N, ∑ k, ∑ i, p i*‖a n k i*z ((n:ℤ)-d i) (R i k) - z n k‖^2)
      ≤ ∑ i, p i*((d i:ℝ) * (Fintype.card K : ℝ)) := by
  let E (n : ℤ) := ∑ k, ‖z n k‖^2
  have lo : ∀ n, 0 ≤ E n := fun n => sum_nonneg fun _ _ => sq_nonneg _
  have hi : ∀ n, E n ≤ (Fintype.card K : ℝ) := by
    intro n
    calc E n
      _ ≤ ∑ _k : K, (1:ℝ) := sum_le_sum fun k _ =>
        by nlinarith [hz n k,norm_nonneg (z n k)]
      _ = _ := by simp
  have per (n : ℤ) : (∑ k, ∑ i, p i*‖a n k i*z (n-d i) (R i k) - z n k‖^2) =
      (∑ i, p i*E (n-d i)) - E n := by
    simp_rw [variance p (fun i => a n _ i*z (n-d i) (R i _)) _ hp (hr n _)]
    rw [sum_sub_distrib,sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [norm_mul,ha,one_mul,← mul_sum]
    exact congrArg (p i * ·) (Equiv.sum_comp (R i) (fun k => ‖z (n-d i) k‖^2))
  simp_rw [per]
  rw [sum_sub_distrib,sum_comm]
  apply sub_le_iff_le_add.mpr
  have he : ∑ n ∈ range N, E n =
      ∑ i, p i*(∑ n ∈ range N, E n) := by rw [← sum_mul,hp,one_mul]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,←mul_add,add_comm ((d i : ℝ)*_)]
  exact mul_le_mul_of_nonneg_left (lag E _ lo hi N (d i)) (hn i)

end PeakFlat
