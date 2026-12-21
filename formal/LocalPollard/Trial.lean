import LocalPollard.Excess

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard
variable {p q a b t z w σ : ℝ}

/-- One of the quadratic minorants. Its supremum over
0 ≤ z ≤ min p q b is the sharp limiting cost. -/
noncomputable def trial (p q b z : ℝ) := z*(p+q+b-1-z)

theorem trial_le (hz : 0 ≤ z) (hp : z ≤ p) (hq : z ≤ q) (hb : b ≤ 1) :
    trial p q b z ≤ p*q := by
  unfold trial
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq),
    mul_nonneg hz (sub_nonneg.mpr hb)]

theorem trial_separated (hz : 0 ≤ z) (hp : z ≤ p) (hq : z ≤ q) (hb : b ≤ 1)
    (hs : 0 ≤ p+q+b-1) :
    (p+q)*trial p q b z ≤ p*q*(p+q+b-1) := by
  unfold trial
  rcases le_total ((p+q)*z) (p*q) with h | h
  · linarith only [mul_le_mul_of_nonneg_right h hs,
      mul_nonneg (show 0 ≤ p+q by linarith) (sq_nonneg z)]
  · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hb),
      mul_nonneg (show 0 ≤ p+q by linarith)
        (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))]

theorem trial_full (hz : 0 ≤ z) (ha : z ≤ b) (hw : 0 ≤ w)
    (hp' : 0 ≤ p) (hb : b ≤ p+w) :
    (p+w)*trial p (1-w) b z ≤ b*p^2 := by
  unfold trial
  rcases le_total ((p+w)*z) (p^2) with h | h
  · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha),
      mul_nonneg hz (sq_nonneg w)]
  · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hb),
      mul_nonneg (add_nonneg hp' hw) (sq_nonneg (p-z))]

theorem trial_saturated (hp : z ≤ p) (hb : p+(1-q) ≤ b) :
    trial p q b z ≤ p*(q+b-1) := by
  unfold trial
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ q+b-1-z by linarith)]

theorem trial_split (p q b z t : ℝ) :
    trial p q b z = trial (p-t) (q-t) b (z-t) + t*(p+q+b-1-t) := by
  unfold trial
  ring

theorem trial_mono_left (hz : 0 ≤ z) (hp : p ≤ q) (a b : ℝ) :
    trial p a b z ≤ trial q a b z :=
  mul_le_mul_of_nonneg_left (by linarith : p+a+b-1-z ≤ q+a+b-1-z) hz

theorem trial_mono_test (hz : 0 ≤ z) (ha : a ≤ b) (p q : ℝ) :
    trial p q a z ≤ trial p q b z :=
  mul_le_mul_of_nonneg_left (by linarith : p+q+a-1-z ≤ p+q+b-1-z) hz

end LocalPollard
