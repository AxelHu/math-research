import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

/-! The entropy cost of a conditional drift, with the zero entries included. -/

theorem root_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b)^2 ≤ a * log (a / b) - a + b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.sq_sqrt hb.le]
  have h := log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 ha))
  rw [log_div (Real.sqrt_pos.2 hb).ne' (Real.sqrt_pos.2 ha).ne',
      log_sqrt hb.le, log_sqrt ha.le] at h
  have key := mul_le_mul_of_nonneg_left h ha.le
  have cancel : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.2 ha).ne']
    nlinarith [congrArg (fun v => v * √b) (Real.sq_sqrt ha.le)]
  rw [log_div ha.ne' hb.ne']
  rw [mul_sub a (√b / √a), cancel] at key
  nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

variable {D : Type*} [Fintype D]

theorem drift_cost (p u : D → ℝ) (hp : ∀ d, 0 ≤ p d) (hu : ∀ d, 0 < u d)
    (sp : ∑ d, p d = 1) (su : ∑ d, u d = 1) :
    (∑ d, |p d - u d|)^2 ≤ 4 * ∑ d, p d * log (p d / u d) := by
  let f := fun d => |√(p d) - √(u d)|
  let g := fun d => √(p d) + √(u d)
  have hpair (d : D) : |p d - u d| = f d * g d := by
    dsimp [f, g]
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg (p d)) (sqrt_nonneg (u d))),
      ← abs_mul, mul_comm (_ - _), ← sq_sub_sq, sq_sqrt (hp d), sq_sqrt (hu d).le]
  have hf : ∑ d, f d ^ 2 ≤ ∑ d, p d * log (p d / u d) := by
    have h := sum_le_sum (s := (univ : Finset D))
      (fun i _ => root_cost (hp i) (hu i))
    rw [sum_add_distrib, sum_sub_distrib, su, sp] at h
    simpa only [f, sq_abs, sub_add_cancel] using h
  have hg : ∑ d, g d ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ d, (2 * p d + 2 * u d) := by
        refine sum_le_sum fun d _ => ?_
        dsimp [g]
        nlinarith [sq_sqrt (hp d), sq_sqrt (hu d).le,
          sq_nonneg (√(p d) - √(u d))]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sp, su]; norm_num
  simp_rw [hpair]
  calc
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ f g
    _ ≤ (∑ d, f d ^ 2) * 4 :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun i _ => sq_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hf (by norm_num)

end VariationTests
