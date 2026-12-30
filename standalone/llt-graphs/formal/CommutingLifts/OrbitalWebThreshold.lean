module
public import CommutingLifts.OrbitalWebCompanion
public import Mathlib.Tactic.LinearCombination

/-!
# The two transverse double points and the complementary-minor degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Threshold

variable {R : Type*} [CommRing R]

theorem double {a c u w : R} (ha : IsUnit a) (hc : IsUnit c)
    (h : u*w = 0) (e : a*u+c*w = 0) :
    u^2 = 0 ∧ w^2 = 0 := by
  constructor
  · apply ha.mul_right_inj.mp
    linear_combination u*e - c*h
  · apply hc.mul_right_inj.mp
    linear_combination w*e - a*h

/-- At the exhibited pair of adjacent blocks the top right corner block
has an extra quadratic coefficient t from its (2,1) entry. Even so the
four corner equations and a single off-diagonal entry cut out precisely
the infinitesimal line of length two. -/
theorem corner (a u v w c t : R) :
    (a+w = 0 ∧ a+c+a*c*t = 0 ∧ u+v+w = 0 ∧ u+c = 0 ∧ a*(v+w) = 0) ↔
    (a = -w ∧ u = -w ∧ v = 0 ∧ c = w ∧ w^2 = 0) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    have h₆ : a*c = 0 := by
      linear_combination a*h₄ - a*h₃ + h₅
    have ha : a = -w := by linear_combination h₁
    have hc : c = w := by linear_combination h₂ - h₁ - t*h₆
    have hu : u = -w := by linear_combination h₄ - hc
    have hv : v = 0 := by linear_combination h₃ - hu
    refine ⟨ha, hu, hv, hc, ?_⟩
    linear_combination -w*hc + c*ha - h₆
  · rintro ⟨rfl, rfl, rfl, rfl, h⟩
    refine ⟨by ring, ?_, by ring, by ring, ?_⟩
    · linear_combination -t*h
    · linear_combination -h

/-- The coefficient isolated by the maximal possible exponent of each
entry is above the complementary-minor bound exactly past the rank cut. -/
theorem rank_cut {r p j : ℕ} (hr : 0 < r) (hj : j ≤ p) :
    p/r < j ↔ p-j < j*(r-1) := by
  rw [Nat.div_lt_iff_lt_mul hr, Nat.mul_sub, Nat.mul_one]
  have : j ≤ j*r := Nat.le_mul_of_pos_right j hr
  omega

end Threshold

end OrbitalWeb

end
end CommutingLifts
