import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic part of the sharp second remainder estimate.
The variables s, E, H are the sum, pair weight and missing probability
of the list of ratios. The next two elementary coefficients are f, g. -/

noncomputable section
namespace SharpRemainder

def leading (s E H f g : ℝ) : ℝ :=
  (s^2 + s/3 + 1/3)*E + (7*s/3 + 1)*f + 5*g/3 + E^2/2 +
    H*((3*s - 1)*E/4 + f/2) + H^2*E/6

def first (s H : ℝ) : ℝ := (s - 1 + H)/2

def envelope (s E H : ℝ) : ℝ :=
  (1 + s)^2 * E + 4*(1 + s)*(s + E)*first s H

def residual (s H : ℝ) : ℝ :=
  (2-s)*(1+s)/54 + H*(37*s-17)/108 + H^2/6

theorem difference (s E H f g : ℝ) :
    leading s E H f g - 11/54 * envelope s E H =
      E * residual s H + (E - 2*first s H)*(E/2 + 11*s*(1+s)/27) +
      (7*s/3 + 1 + H/2)*f + 5*g/3 := by
  unfold leading envelope residual first
  ring

theorem residual_small {s H : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hH : 1-s ≤ H) : 1/27 ≤ residual s H := by
  have h : 0 ≤ (H-1+s)*(18*(H-1+s)+s+19) := by
    have hn : 0 ≤ H-1+s := by linarith
    positivity
  unfold residual
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+21*s by positivity)]

theorem residual_large {s H : ℝ} (hs : 1 ≤ s)
    (hH : 0 ≤ H) : (2-s)*(1+s)/54 ≤ residual s H := by
  unfold residual
  have ht : 0 ≤ 37*s-17 := by linarith
  linarith [mul_nonneg hH ht, sq_nonneg H]

end SharpRemainder
