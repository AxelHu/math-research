import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Simultaneous polar equations in one affine chart. Degrees are
ordinary polynomial degrees, so a chart with the full-degree section v
nonvanishing at infinity is used. -/

namespace QuinticTangents

section
variable {R : Type*} [CommRing R] [IsDomain R]

theorem split_polar {g d a b f : R}
    (hg : g ≠ 0) (hd : d ≠ 0) (cp : IsCoprime g d)
    (h : g ^ 2 * a + d ^ 2 * b = g * d * f) :
    ∃ p q, f = p + q ∧ g ∣ p ∧ d ∣ q ∧ d * p = g * a ∧ g * q = d * b := by
  have ha : d ∣ a := by
    apply (cp.symm.pow_right (n := 2)).dvd_of_dvd_mul_left
    exact ⟨g*f - d*b, by linear_combination h⟩
  have hb : g ∣ b := by
    apply (cp.pow_right (n := 2)).dvd_of_dvd_mul_left
    exact ⟨d*f - g*a, by linear_combination h⟩
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  refine ⟨g*a', d*b', ?_, dvd_mul_right _ _, dvd_mul_right _ _, by ring, by ring⟩
  apply mul_left_cancel₀ (mul_ne_zero hg hd)
  linear_combination -h

end

open Polynomial
variable {K : Type*} [Field K]
variable {g d u v F p q r s : K[X]}

/-- A cross-difference of small enough degree is zero. -/
theorem cross_equal (cp : IsCoprime g d)
    (hu : u * F = p + q) (hv : v * F = r + s)
    (hp : g ∣ p) (hq : d ∣ q) (hr : g ∣ r) (hs : d ∣ s)
    (cut : max (v.natDegree + p.natDegree) (u.natDegree + r.natDegree) <
      g.natDegree + d.natDegree) (hg : g ≠ 0) (hd : d ≠ 0) :
    v*p = u*r := by
  have h₁ : g ∣ v*p - u*r := dvd_sub (dvd_mul_of_dvd_right hp _)
    (dvd_mul_of_dvd_right hr _)
  have h₂ : d ∣ v*p - u*r := by
    rw [show v*p-u*r = u*s-v*q by linear_combination u*hv - v*hu]
    exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right hq _)
  by_contra hh
  have low := natDegree_le_of_dvd (cp.mul_dvd h₁ h₂) (sub_ne_zero.mpr hh)
  rw [natDegree_mul hg hd] at low
  exact (not_le.mpr cut) (low.trans ((natDegree_sub_le _ _).trans
    (max_le_max (natDegree_mul_le) (natDegree_mul_le))))

/-- Once the v-equation has full degree, the u-equation cannot lose
degree through cancellations. -/
theorem column_cost {c : ℕ} (h : v * p = u * r) (hv : v ≠ 0)
    (hr : r.natDegree ≤ v.natDegree + c) :
    p.natDegree ≤ u.natDegree + c := by
  by_cases hp : p = 0
  · simp [hp]
  have comp := calc
    v.natDegree + p.natDegree = (v*p).natDegree := (natDegree_mul hv hp).symm
    _ = (u*r).natDegree := by rw [h]
    _ ≤ u.natDegree + r.natDegree := natDegree_mul_le
  omega

/-- The common multiplier conclusion when the first generator is
above the sharpened degree threshold. -/
theorem force_divisor {c : ℕ} (cp : IsCoprime g d)
    (hu : u * F = p + q) (hv : v * F = r + s)
    (hp : g ∣ p) (hq : d ∣ q) (hr : g ∣ r) (hs : d ∣ s)
    (hg : g ≠ 0) (hd : d ≠ 0) (hv' : v ≠ 0)
    (huv : u.natDegree ≤ v.natDegree)
    (budget : 2 * v.natDegree + c < g.natDegree + d.natDegree)
    (pu : p.natDegree ≤ v.natDegree + c) (rv : r.natDegree ≤ v.natDegree + c)
    (small : u.natDegree + c < g.natDegree) :
    d ∣ u * F := by
  have a := cross_equal cp hu hv hp hq hr hs (by omega) hg hd
  have b := column_cost a hv' rv
  have h : p = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd hp hn
    omega
  rwa [hu, h, zero_add]

end QuinticTangents
