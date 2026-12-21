import PlanarPins.Equality

/-! A family testing the dependence of stability on the distance to one half. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


namespace Example

def ramp (t u k c x : ℝ) := min c (max (t*x) (t*u+k*(x-u)))

def endPay (t u : ℝ) := stop t+bend t*u
def endTime (t u : ℝ) := endPay t u-t*u+u
def pin (t u : ℝ) := ramp t u 2 t
def pay (t u : ℝ) := ramp t u 1 (endPay t u)
def space (t u y : ℝ) := y+pay t u (1-y)-endPay t u
def mass (t u y : ℝ) := y+space t u y

variable {t u k c x y : ℝ}

theorem ramp_left (ht : t ≤ k) (hx : x ≤ u) :
    ramp t u k c x = min c (t*x) := by
  unfold ramp
  exact congrArg (min c) (max_eq_left (by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr hx)]))

theorem ramp_right (ht : t ≤ k) (hx : u ≤ x) :
    ramp t u k c x = min c (t*u+k*(x-u)) := by
  unfold ramp
  exact congrArg (min c) (max_eq_right (by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)]))

theorem ramp_profile (hn : 0 ≤ c) (hc : c ≤ t) (ht : t ≤ k) (hu : 0 ≤ u) :
    Profile k c (ramp t u k c) := by
  have h₀ := hn.trans hc
  have h₁ := h₀.trans ht
  constructor
  · rw [ramp_left ht hu,mul_zero,min_eq_right hn]
  · intro x hx
    exact le_min (by linarith only [mul_le_mul_of_nonneg_left hx.2 hn])
      ((mul_le_mul_of_nonneg_right hc hx.1).trans (le_max_left _ _))
  · intro x _ y _ hxy
    exact min_le_min le_rfl (max_le_max (mul_le_mul_of_nonneg_left hxy h₀)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy u) h₁)))
  · intro x y _ hxy _
    have hm : max (t*y) (t*u+k*(y-u)) ≤ max (t*x) (t*u+k*(x-u)) + k*(y-x) := by
      exact max_le (by linarith only [le_max_left (t*x) (t*u+k*(x-u)),
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hxy)])
        (by linarith only [le_max_right (t*x) (t*u+k*(x-u))])
    unfold ramp
    rcases le_total c (max (t*x) (t*u+k*(x-u))) with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left c (max (t*y) (t*u+k*(y-u))),mul_nonneg h₁ (sub_nonneg.mpr hxy)]
    · rw [min_eq_right h]
      linarith only [min_le_right c (max (t*y) (t*u+k*(y-u))),hm]

structure Range (t u : ℝ) : Prop where
  above : 1/2 ≤ t
  below : t ≤ 3/4
  start : 0 ≤ u
  finish : u ≤ 1/2

end Example

end PlanarPins
