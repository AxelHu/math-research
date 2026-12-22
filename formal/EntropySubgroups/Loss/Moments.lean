import EntropySubgroups.Theta.Basic
import EntropySubgroups.Section.Basic

/-!
# Quadratic costs for the discrete Gaussian

A comparison with a translate of a different Gaussian will be made
after projection modulo p. Here we record the costs before projection.
-/

noncomputable section

open Finset Real
open EntropySubgroups.Theta
namespace EntropySubgroups.Loss

def moment (s : ℝ) := ∑' z : ℤ, (z : ℝ)^2 * law s z

def cost (s r : ℝ) := log (partition r) + moment s / (2*r^2)

variable {s r : ℝ}

theorem log_law (hs : 0 < s) (x : ℤ) :
    -log (law s x) = log (partition s) + (x : ℝ)^2 / (2*s^2) := by
  rw [law, log_div (kernel_pos s x).ne' (partition_pos hs).ne', kernel, log_exp]
  ring

theorem centered (hs : 0 < s) : HasSum (fun z : ℤ => (z : ℝ) * law s z) 0 := by
  have hh := (law_second_summable hs).add (law_hasSum hs).summable
  have hf : Summable (fun z : ℤ => (z : ℝ) * law s z) := by
    refine Summable.of_norm_bounded hh fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (law_pos hs _)]
    have h : |(z : ℝ)| ≤ (z : ℝ)^2 + 1 := by
      nlinarith only [sq_nonneg (|(z : ℝ)|-1), sq_abs (z : ℝ), sq_nonneg (z : ℝ)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (law_pos hs z).le
  rw [hf.hasSum_iff]
  have h := (Equiv.neg ℤ).tsum_eq (fun z : ℤ => (z : ℝ) * law s z)
  have he (z : ℤ) : law s (-z) = law s z := by simp [law, kernel]
  simp only [Equiv.neg_apply, he, Int.cast_neg, neg_mul, tsum_neg] at h
  linarith only [h]

theorem shifted_cost (hs : 0 < s) (hr : 0 < r) (x : ℤ) :
    HasSum (fun y : ℤ => law s y * (-log (law r (x+y))))
      (cost s r + (x : ℝ)^2 / (2*r^2)) := by
  have a := (law_hasSum hs).mul_right (log (partition r) + (x:ℝ)^2 / (2*r^2))
  have b := (centered hs).mul_right ((x:ℝ) / r^2)
  have c := (law_second_summable hs).hasSum.div_const (2*r^2)
  have h := (a.add b).add c
  convert h using 1
  · ext y
    rw [log_law hr, Int.cast_add]
    field_simp
    ring
  · unfold cost moment
    ring

theorem own_cost (hs : 0 < s) :
    HasSum (fun y : ℤ => law s y * (-log (law s y))) (cost s s) := by
  simpa using shifted_cost hs hs 0

theorem gibbs_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log a - log b) ≥ a - b := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne', mul_sub a (b / a), mul_div_cancel₀ _ ha.ne'] at h
  linarith only [h]

end EntropySubgroups.Loss
