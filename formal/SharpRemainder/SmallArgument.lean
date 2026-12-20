import SharpRemainder.Generating

/-! At a small positive argument the tail after degree one is bounded
by a geometric sum. The argument can be arbitrarily large if there
are no positive masses. -/

noncomputable section
namespace SharpRemainder.Law

variable {a ζ u : ℝ} {xs : List ℝ}

theorem exp_upper (hz : 0 ≤ ζ) (hl : ζ < 1) :
    (1-ζ)*(Real.exp ζ-1-ζ) ≤ ζ^2/2 := by
  have he := Real.exp_bound' hz hl.le (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl.le),
    pow_nonneg hz 3, pow_nonneg hz 4]

theorem gen_upper (hz : 0 ≤ ζ) (h : bound a xs) (hu : 0 ≤ u)
    (hl : total ζ xs*u < 1) :
    (1-total ζ xs*u)*(gen u ζ xs - 1 - total ζ xs*u) ≤ pair ζ xs*u^2 := by
  induction xs with
  | nil =>
    rw [total] at hl
    rw [gen,total,pair]
    linarith [exp_upper (mul_nonneg hz hu) hl]
  | cons x xs ih =>
    have hx := h.head.1
    have hb := total_nn hz h.tail
    have hu' := mul_nonneg hx hu
    rw [total] at hl
    have he := sub_nonneg.mpr (gen_linear hz h.tail hu)
    have hp := mul_nonneg (mul_nonneg hu' (add_nonneg (mul_nonneg hb hu) hu'))
      (add_nonneg he (mul_nonneg hb hu))
    rw [gen,total,pair]
    linarith [ih h.tail (by linarith)]

end SharpRemainder.Law
