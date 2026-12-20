import SharpRemainder.Transition

/-! Sharp lower one-step inequality with its explicit positive slack. -/

noncomputable section
namespace SharpRemainder

def potential (x : Data) := x.A+x.B+11/54 * x.r^2*x.A

namespace Step

variable {x y : Data} {L w : ℝ}

theorem mass_square (h : Step x y L w) :
    x.r^2*x.e+2*x.r*x.p*x.A - (x.r^2*x.A - y.r^2*y.A) =
      x.r^2*x.P*w/2 + 2*x.r*x.p*(x.A-y.A) + x.p^2*y.A := by
  rw [h.mass]
  linarith [congrArg (fun z : ℝ => x.r^2*z) h.correction]

theorem loss (h : Step x y L w) :
    L - potential x + potential y ≥
      (L-logPartial x) + 17/432*x.r^2*x.P*w := by
  have ht := rest_lower x.b_nonneg x.e_upper x.P_nonneg x.P_lower
    h.pos x.f_nonneg h.lower h.upper
  have hu := mul_nonneg (mul_nonneg x.r_nonneg x.p_nonneg) (sub_nonneg.mpr h.decrease)
  have hv := mul_nonneg (sq_nonneg x.p) y.A_nonneg
  change -x.r^2*x.P*w/16 ≤ _ at ht
  unfold potential
  linarith [h.split,h.mass_square,x.quartic_lower]

theorem potential_le (h : Step x y L w) : potential x ≤ L + potential y := by
  have hp := mul_nonneg (mul_nonneg (sq_nonneg x.r) x.P_nonneg) h.pos
  linarith [h.loss, h.fifth]

theorem potential_lt (h : Step x y L w) (hx : 0 < x.E) :
    potential x < L + potential y := by
  have hp := mul_nonneg (mul_nonneg (sq_nonneg x.r) x.P_nonneg) h.pos
  linarith [h.loss, h.strict hx]

end Step
end SharpRemainder
