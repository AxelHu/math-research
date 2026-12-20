import SharpRemainder.LogCharge

/-! A uniform logarithmic bound summed over the actual masses. -/

noncomputable section
namespace SharpRemainder.Law

open SharpRemainder.LogTail

theorem log_bound {a b ζ : ℝ} {xs : List ℝ} (hz : 0 ≤ ζ) (h : bound a xs)
    (ht : total ζ xs ≤ b) (hl : b < 1) :
    total ζ xs * gap b + weight b (total ζ xs) (pair ζ xs)*b^4/5 ≤
    b*(Real.log (gen (1/(1-b)) ζ xs) -
      charge b (total ζ xs) (pair ζ xs) (triple ζ xs) (fourth ζ xs)) := by
  have hb := (total_nn hz h).trans ht
  induction xs with
  | nil =>
    rw [gen,Real.log_exp,total,pair,triple,fourth,diffuse_charge]
    unfold weight
    linarith [mul_le_mul_of_nonneg_left (diffuse hb hl) hz]
  | cons x xs ih =>
    have hx := h.head.1
    rw [total] at ht
    have hx' : x ≤ b := by linarith [total_nn hz h.tail]
    have hu : 0 < 1/(1-b) := one_div_pos.mpr (sub_pos.mpr hl)
    have hg : 0 < gen (1/(1-b)) ζ xs :=
      lt_of_lt_of_le zero_lt_one (gen_ge_one hz h.tail hu.le)
    simp only [gen,total,pair,triple,fourth]
    rw [Real.log_mul (by positivity) hg.ne',insert_atom,insert_weight]
    linarith [ih h.tail (by linarith),atom hx hx' hl]

end SharpRemainder.Law
