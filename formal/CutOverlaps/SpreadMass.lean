import CutOverlaps.RatioResolution

/-! Masses of nested cells. Repeated atom values are
retained in the exact point mass at the fine endpoint. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} (p : Law E) (f : E → L) (z : E)

theorem bounded (i : Fin p.size) : part p f z i ≤ p.weight i := by
  unfold part
  split <;> [exact le_rfl;exact (p.positive _).le]

theorem unit : size p f z ≤ 1 :=
  (sum_le_sum fun i _ => bounded p f z i).trans_eq p.one

theorem live (i : Fin p.size) : p.fiber i ≤ size p f (p.value i) := by
  rw [p.fiber_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i eq
    rw [part,if_pos (congrArg f eq)]
  exact nn p f _ _

variable {f g : E → L}

theorem shrink (finer : ∀ x y, g x = g y → f x = f y) :
    size p g z ≤ size p f z := by
  refine sum_le_sum fun i _ => ?_
  by_cases eq : g (p.value i) = g z
  · simp only [part,if_pos eq,if_pos (finer _ _ eq),le_refl]
  rw [part,if_neg eq]
  exact nn p f z i

theorem price_drop {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 - a/b ≤ bits a - bits b := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have small : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  have u := (div_le_one hb).mpr hab
  rw [bits,bits,←sub_div,le_div_iff₀ log_two_pos]
  linarith only [h,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr u)]

end CutOverlaps.Dictionary.Cell
