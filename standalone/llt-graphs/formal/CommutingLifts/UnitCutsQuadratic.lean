module
public import CommutingLifts.UnitCutsMixed

/-!
# Vanishing of both remainders in the quadratic Artin quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Quadratic

variable {S : Type*} [CommRing S] {t A B C : S} {i n l m : ℕ}

/-- The projection to the coefficient of t, with the coefficient
ring viewed inside its rank two algebra. -/
structure Coordinate (S : Type*) [CommRing S] where
  coeff : S → S
  zero : coeff 0 = 0
  scalar : ∀ {w}, coeff w = 0 → ∀ a, coeff (w*a) = w * coeff a

lemma Coordinate.detect (f : Coordinate S) {w a : S} (h : f.coeff w = 0)
    (hu : IsUnit (f.coeff a)) (hw : w*a = 0) : w = 0 := by
  have e := f.scalar h a
  rw [hw, f.zero] at e
  exact hu.mul_right_cancel (by simpa using e.symm)

lemma nil {x : S} {a d : ℕ} (h : x ^ a = 0) (u : a ≤ d) :
    x ^ d = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [pow_add, h, zero_mul]

lemma annihilate (e : A*B + t^m*C = 0) (d : t^(i+m) = 0) :
    (t^i*B)*A = 0 := by
  calc
    _ = t^i*(A*B+t^m*C)-t^(i+m)*C := by rw [pow_add]; ring
    _ = 0 := by rw [e,d]; simp

theorem remainders (f : Coordinate S) (h : t^(l+1) = 0)
    (sz₁ : l+1 ≤ i+m) (sz₂ : l+1 ≤ n+m) (sz₃ : l+1 ≤ i+n)
    (e : A*B + t^m*C = 0) (a : IsUnit (f.coeff A)) (b : IsUnit (f.coeff B))
    (hi : f.coeff (t^i*B) = 0) (hn : f.coeff (t^n*A) = 0) :
    t^i*B = 0 ∧ t^n*A = 0 ∧ t^(i+n) = 0 := by
  refine ⟨f.detect hi a (annihilate e (nil h sz₁)), ?_, nil h sz₃⟩
  rw [mul_comm A B] at e
  exact f.detect hn b (annihilate e (nil h sz₂))

theorem survive (h : t^l ≠ 0) (hu : IsUnit A) : t^l*A ≠ 0 := by
  intro e
  exact h (hu.mul_right_cancel (by simpa using e))

end Quadratic

end UnitCuts

end
end CommutingLifts
