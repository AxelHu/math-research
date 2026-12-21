import SeparatedIndicators.Hinge
import Mathlib.Tactic.FieldSimp

/-!
The leading inclusion may be reduced while keeping every later inclusion
fixed. The two terms in the maximum protect the singleton constraint
and all later nonzero prefixes respectively.
-/

noncomputable section
namespace SeparatedIndicators.Cubic

def floorValue (r P : ℝ) := (2*r+1)*(1-P)
def step (r P Q : ℝ) := max (2*(Q-P)) (r*(Q-P)/(P*Q))

theorem phase_bounds {r : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1) :
    7/10 < r ∧ r < 71/100 := by
  constructor
  · by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h hr.le, h, hs]
  · by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h hr.le, h, hs]

theorem floor_at_end {r : ℝ} (hs : 2*r^2 = 1) :
    floorValue r r = r := by
  unfold floorValue
  linarith only [hs]

theorem floor_le {r P : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1) (hP : P ≤ r) :
    r ≤ floorValue r P := by
  have e := floor_at_end hs
  unfold floorValue at *
  linarith only [e, mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*r+1 by positivity)]

theorem step_bounds {r P Q : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 1/2 ≤ P) (hq : P < Q) (hu : Q ≤ r) :
    0 ≤ step r P Q ∧ step r P Q ≤ 1/2 := by
  have hP : 0 < P := by linarith only [hp]
  have hQ : 0 < Q := hP.trans hq
  have hl := (phase_bounds hr hs).2
  constructor
  · exact le_trans (by linarith only [hq] : 0 ≤ 2*(Q-P)) (le_max_left _ _)
  apply max_le
  · linarith only [hp, hu, hl]
  rw [div_le_iff₀ (mul_pos hP hQ)]
  have h₁ := mul_le_mul_of_nonneg_right hu hP.le
  have h₂ := mul_le_mul_of_nonneg_right hp hQ.le
  have h₃ := mul_le_mul_of_nonneg_right hl.le hQ.le
  linarith only [h₁,h₂,h₃,hQ]

theorem step_prefix {r P Q b W h x : ℝ} (hr : 0 < r) (hs : 2*r^2 = 1)
    (hp : 0 < P) (hq : P < Q) (hb : b ≤ 1-r)
    (hh : h ≤ 1/2) (he : P*((1-b)*x+W) ≤ h) :
    Q*((1-b)*(x-step r P Q)+W) ≤ h := by
  have hQ := hp.trans hq
  have hd : r*(Q-P) ≤ step r P Q * (P*Q) :=
    (div_le_iff₀ (mul_pos hp hQ)).mp (le_max_right _ _)
  have hae := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-b by linarith only [hb,hr])
  have hbe := mul_le_mul_of_nonneg_right (show r ≤ 1-b by linarith only [hb])
    (mul_nonneg hr.le (sub_nonneg.mpr hq.le))
  have hse := congrArg (fun t : ℝ => (Q-P)*t) hs
  apply le_of_mul_le_mul_left _ hp
  linarith only [hae,hbe,hse,mul_le_mul_of_nonneg_left he hQ.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq.le)]

theorem step_single {r P Q x : ℝ} (hx : x ≤ 2*(1-P)) :
    x-step r P Q ≤ 2*(1-Q) := by
  have h : 2*(Q-P) ≤ step r P Q := le_max_left _ _
  linarith only [hx,h]

end SeparatedIndicators.Cubic
