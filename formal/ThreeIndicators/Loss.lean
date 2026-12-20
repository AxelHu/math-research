import ThreeIndicators.Polynomial
import Mathlib.Tactic.FieldSimp

/-! The loss function and cancellation of the common denominator in (19). -/

noncomputable section
namespace ThreeIndicators
open Formula

namespace Formula

theorem eval_number (u v : ℝ) (n : ℕ) :
    eval u v (OfNat.ofNat n) = (n:ℝ) := rfl
@[simp] theorem eval_1 (u v : ℝ) : eval u v 1 = 1 := by
  simpa using eval_number u v 1
@[simp] theorem eval_2 (u v : ℝ) : eval u v 2 = 2 := by
  simpa using eval_number u v 2
@[simp] theorem eval_3 (u v : ℝ) : eval u v 3 = 3 := by
  simpa using eval_number u v 3
@[simp] theorem eval_6 (u v : ℝ) : eval u v 6 = 6 := by
  simpa using eval_number u v 6
@[simp] theorem eval_12 (u v : ℝ) : eval u v 12 = 12 := by
  simpa using eval_number u v 12
@[simp] theorem eval_18 (u v : ℝ) : eval u v 18 = 18 := by
  simpa using eval_number u v 18
@[simp] theorem eval_37 (u v : ℝ) : eval u v 37 = 37 := by
  simpa using eval_number u v 37
@[simp] theorem eval_63 (u v : ℝ) : eval u v 63 = 63 := by
  simpa using eval_number u v 63
@[simp] theorem eval_78 (u v : ℝ) : eval u v 78 = 78 := by
  simpa using eval_number u v 78
@[simp] theorem eval_102 (u v : ℝ) : eval u v 102 = 102 := by
  simpa using eval_number u v 102
@[simp] theorem eval_270 (u v : ℝ) : eval u v 270 = 270 := by
  simpa using eval_number u v 270
@[simp] theorem eval_add (u v : ℝ) (p q : Formula) :
    eval u v (p+q) = eval u v p + eval u v q := rfl
@[simp] theorem eval_mul (u v : ℝ) (p q : Formula) :
    eval u v (p*q) = eval u v p * eval u v q := rfl
@[simp] theorem eval_sq (u v : ℝ) (p : Formula) :
    eval u v p.sq = (eval u v p)^2 := by rw [sq,eval_mul,pow_two]
@[simp] theorem eval_cube (u v : ℝ) (p : Formula) :
    eval u v p.cube = (eval u v p)^3 := by
  rw [cube,eval_mul,eval_mul]
  ring
@[simp] theorem eval_root₂ (u v : ℝ) : eval u v root₂ = Real.sqrt 2 := rfl
@[simp] theorem eval_root₃ (u v : ℝ) : eval u v root₃ = Real.sqrt 3 := rfl

@[simp] theorem eval_gap₁ (u v : ℝ) : eval u v gap₁ = u := rfl
@[simp] theorem eval_gap₂ (u v : ℝ) : eval u v gap₂ = v := rfl

end Formula

def gain : ℝ := 63 + 6*Real.sqrt 3 - 18*Real.sqrt 2 - 18*Real.sqrt 2*Real.sqrt 3

def chi : ℝ :=
  (102*Real.sqrt 2 + 78*Real.sqrt 2*Real.sqrt 3 - 270 - 37*Real.sqrt 3)/12

theorem chi_lb : 1/10 < chi := by
  unfold chi
  linarith only [bounds_two.1, bounds_three.2, bounds_six.1]

def penalty (x y z : ℝ) : ℝ :=
  let r := 1-y/x
  let t := 1-z/y
  r^2 + r*t + t^2

def rationalClock := clockBound (1 + gap₁ + gap₂) (1 + gap₂) 1

theorem certificate_difference (u v : ℝ) :
    certificate.num.eval u v - certificate.den.eval u v =
      12 * ((1+u+v)*(1+v))^2 *
        (rationalClock.den.eval u v * gain - rationalClock.num.eval u v) -
      12 * rationalClock.den.eval u v * chi *
        ((u*(1+v))^2+u*v*(1+u+v)*(1+v)+(v*(1+u+v))^2) := by
  simp [certificate,rationalClock,gain,chi]
  ring

theorem penalty_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((1+u+v)*(1+v))^2 * penalty (1+u+v) (1+v) 1 =
      (u*(1+v))^2+u*v*(1+u+v)*(1+v)+(v*(1+u+v))^2 := by
  have hx : 0 < 1+u+v := by positivity
  have hy : 0 < 1+v := by positivity
  unfold penalty
  dsimp
  field_simp
  ring

structure Represents (u v : ℝ) (r : Ratio) (a : ℝ) : Prop where
  pos : 0 < r.den.eval u v
  eq : r.num.eval u v = a * r.den.eval u v

theorem certificate_identity {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : Represents u v rationalClock a) :
    certificate.num.eval u v - certificate.den.eval u v =
      (12 * ((1+u+v)*(1+v))^2 * rationalClock.den.eval u v) *
        (gain - chi * penalty (1+u+v) (1+v) 1 - a) := by
  rw [certificate_difference,← penalty_eq hu hv,hr.eq]
  ring

theorem rational_clock_bound {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : Represents u v rationalClock a) :
    a ≤ gain - chi * penalty (1+u+v) (1+v) 1 := by
  have ht := sub_nonneg.mpr (polynomial_comparison hu hv)
  rw [certificate_identity hu hv hr] at ht
  have := hr.pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (by positivity))

theorem rational_clock_strict {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < u+v) (hr : Represents u v rationalClock a) :
    a < gain - chi * penalty (1+u+v) (1+v) 1 := by
  have ht := sub_pos.mpr (polynomial_strict hu hv hp)
  rw [certificate_identity hu hv hr] at ht
  have := hr.pos
  exact sub_pos.mp (pos_of_mul_pos_right ht (by positivity))

end ThreeIndicators
