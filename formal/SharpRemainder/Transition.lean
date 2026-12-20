import SharpRemainder.Data

/-! The one-step identities use only elementary symmetric data through
degree four, the logarithmic increment and the exponential excess. -/

noncomputable section
namespace SharpRemainder

def logFourth (x : Data) := x.b^2*x.e+2*x.b*x.f+x.g-x.e^2/2

def logPartial (x : Data) := x.e+x.b*x.e+x.f+logFourth x

def Q (x : Data) := x.r*x.a*x.e+(3*x.a+x.b)*x.f+x.e^2+2*x.g

structure Step (x y : Data) (L w : ℝ) : Prop where
  mass : y.r = x.r-x.p
  leader : y.a = x.a*(1-x.b)
  pair : y.e = x.e - (2*x.a+x.b)*x.e - 3*x.f + Q x
  retention : y.P = x.P*(1+w)
  lower : x.e+x.f ≤ (1-x.b)*w
  upper : w-x.e ≤ 2*x.b*w
  pos : 0 ≤ w
  decrease : y.A ≤ x.A
  fifth : logPartial x ≤ L
  strict : 0 < x.E → logPartial x < L

namespace Step

variable {x y : Data} {L w : ℝ}

theorem first_id (x : Data) : 2*x.A = x.b-x.a+x.P := by
  unfold Data.A Data.P Data.b first
  ring

theorem drift (h : Step x y L w) :
    y.b-y.a = x.b-x.a-2*x.e := by
  have hr := h.mass
  unfold Data.r Data.p at hr
  linarith [h.leader]

theorem correction (h : Step x y L w) :
    x.A-y.A = x.e - x.P*w/2 := by
  linarith [h.retention, h.drift, first_id x, first_id y]

theorem quartic_id (x : Data) : x.quartic =
    logFourth x + x.P*(x.b*x.e+x.f)/2 + Q x/3 +
    (3*(x.b-x.a)+2*x.P)*x.P*x.e/12 + 2*x.e^2/3 := by
  unfold Data.quartic leading logFourth Q Data.r Data.b Data.e Data.P Data.f Data.g
  ring

theorem split (h : Step x y L w) :
    L - (x.A + x.B) + (y.A + y.B) =
      x.quartic + (L-logPartial x) + rest x.a x.b x.e x.P w x.f := by
  have hx : x.A = (x.b-x.a+x.P)/2 := by linarith [first_id x]
  have hy : y.A = x.A - x.e + x.P*w/2 := by linarith [h.correction]
  rw [quartic_id]
  unfold Data.B logPartial rest
  rw [h.pair, h.drift, hy, hx]
  ring

end Step
end SharpRemainder
