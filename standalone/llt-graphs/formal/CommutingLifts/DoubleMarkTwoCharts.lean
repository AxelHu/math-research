module
public import CommutingLifts.DoubleMarkIncidence
public import Mathlib.Tactic.LinearCombination

/-!
# Exactness at a simple pivot and at the vertical central chart
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace TwoCharts
variable {R S : Type*} [CommRing R] [CommRing S]

/-- A regular common factor on the two remaining coordinates. -/
theorem diagonal (t a b : R) (ht : ∀ z, t*z = 0 → z = 0) (ha : IsUnit a) (x y : R) :
    t*a*x + t*b*y = 0 ↔ ∃ c, x = -b*c ∧ y = a*c := by
  constructor
  · intro h
    have he : a*x + b*y = 0 := ht _ (by rw [mul_add, ← mul_assoc, ← mul_assoc, h])
    obtain ⟨c, hc⟩ := (ha.dvd : a ∣ y)
    refine ⟨c, ?_, hc⟩
    apply ha.mul_right_inj.mp
    rw [hc, add_eq_zero_iff_eq_neg] at he
    rw [he]
    ring
  · rintro ⟨c, rfl, rfl⟩
    ring

/-- The four source coordinates are the free and vertical generators on the
left, then the free and vertical generators on the right. -/
def relations (f : R →+* S) (a b c d x : R) (y : S) (z : R) (w : S) : Prop :=
  d*x + a*z = 0 ∧
    f c * y + f b * w = 0 ∧
    -f c * f x + f d * y + f b * f z - f a * w = 0

theorem vertical (f : R →+* S) (a b c d : R)
    (ha : IsUnit a) (hdet : IsUnit (f (a*c+b*d)))
    (x : R) (y : S) (z : R) (w : S) :
    relations f a b c d x y z w ↔
      ∃ s, x = a*s ∧ y = f (b*s) ∧ z = -d*s ∧ w = f (-c*s) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨s, rfl⟩ := (ha.dvd : a ∣ x)
    have hz : z = -d*s := by
      apply ha.mul_right_inj.mp
      rw [add_comm, add_eq_zero_iff_eq_neg] at h₁
      rw [h₁]
      ring
    subst z
    simp only [map_mul, map_neg] at h₃
    refine ⟨s, rfl, ?_, rfl, ?_⟩
    · apply hdet.mul_right_inj.mp
      simp only [map_add, map_mul]
      linear_combination (f a) * h₂ + (f b) * h₃
    · apply hdet.mul_right_inj.mp
      simp only [map_add, map_neg, map_mul]
      linear_combination (f d) * h₂ - (f c) * h₃
  · rintro ⟨s,rfl,rfl,rfl,rfl⟩
    simp only [relations, map_neg, map_mul]
    constructor
    · ring
    constructor <;> ring

end TwoCharts

end DoubleMark

end
end CommutingLifts
