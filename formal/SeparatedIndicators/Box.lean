import SeparatedIndicators.Window
import Mathlib.Tactic.NormNum

/-!
Order two with geometric heights. The residual on an outgoing edge
remains as singleton mass. The available part passes to the next
label, and the multiplier is bounded above by the singleton test.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

def target (t w z u : ℝ) := t*z+(w+t)*u
def cap (t w B : ℝ) := (B-1)/(w+t)

theorem cost_change {w t : ℝ} (h : w^2+2*w*t = 1) (z u b : ℝ) :
    u^2+(b+w*(z-u))^2-z^2-b^2 = 2*w*(z-u)*(b-target t w z u) := by
  unfold target
  linarith only [congrArg (fun x : ℝ => x*(z^2-u^2)) h]

theorem cost_le {w t z u b : ℝ} (h : w^2+2*w*t = 1)
    (hw : 0 ≤ w) (hu : u ≤ z) (hb : b ≤ target t w z u) :
    u^2+(b+w*(z-u))^2 ≤ z^2+b^2 := by
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ 2*w by positivity) (sub_nonneg.mpr hu)) (sub_nonpos.mpr hb)
  linarith only [cost_change h z u b,hn]

theorem out_support {w t : ℝ} (h : w^2+2*w*t = 1) (z u : ℝ) :
    w*(target t w z u+w*(z-u)) = z-t*(w*(z-u)) := by
  unfold target
  linarith only [congrArg (fun x : ℝ => x*z) h]

theorem single_loss {w t : ℝ} (h : w^2+2*w*t = 1) (z u : ℝ) :
    w*(target t w z u+w*(z-u))-u = (w+t)*(w*(z-u)) := by
  rw [out_support h]
  linarith only [congrArg (fun x : ℝ => x*(z-u)) h]

theorem singleton_bound {t w B α : ℝ} (hc : 0 < w+t) :
    α ≤ cap t w B ↔ 1 ≤ B-(w+t)*α := by
  rw [cap,le_div_iff₀ hc]
  constructor <;> intro h <;> linarith only [h]

theorem cap_residual {w t B z b u α A A' A'' C : ℝ}
    (hc : 0 < w+t) (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hz : z = B-A'+t*A) (hb : b = C-A+t*A'')
    (hn : C ≤ B) (hconc : A'+A'' ≤ 2*A)
    (hu : u = (b-t*z)/(w+t)) (hα : α = (1-t)*B/(w+t)) :
    u ≤ α := by
  rw [hu,hα]
  apply div_le_div_of_nonneg_right _ hc.le
  rw [hz,hb]
  linarith only [hn,mul_le_mul_of_nonneg_left hconc ht,
    mul_nonneg (sq_nonneg (1-t)) ha]

theorem residual_split (t a b : ℝ) :
    (t*b-a)^2 = t*(b-a)^2+(1-t)*(a^2-t*b^2) := by
  ring

theorem adjacent_gain (B t a b : ℝ) :
    B^2-(B-a+t*b)^2 = 2*(B*a-t*B*b)-(t*b-a)^2 := by
  ring

end SeparatedIndicators.Obstacle
