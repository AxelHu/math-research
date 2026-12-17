import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic checks on the last coefficient comparisons and kernel test. -/

namespace TraceSwitching
variable {F : Type*} [Field F]

/-- h = (q−1)/2 and r = binom(h,2) in the field. -/
theorem pure (h r : F) (s : 2*h+1 = 0) (b : 2*r = h*(h-1)) (c : r^2 = r*h^2) :
    (3 : F) = 0 := by
  have hs : 4*h^2 = 1 := by linear_combination (2*h-1)*s
  have hr : 8*r = 3 := by linear_combination 4*b+hs-2*s
  have he : (8*r)^2 = 2*(8*r)*(4*h^2) := by linear_combination 64*c
  rw [hr, hs] at he
  linear_combination he

theorem permanent (A t C D : F) (hA : A ≠ 0) (ht : t ≠ 0)
    (first : (A*t)*(A*t)^3 + C*A^3 = 0)
    (second : C*C^3 + D*(A*t)^3 = 0) :
    C = -A*t^4 ∧ D = -A*t^13 := by
  have hc : C = -A*t^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hA)
    linear_combination first
  rw [hc] at second
  refine ⟨hc, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hA ht))
  linear_combination second

theorem adjacent (A t : F) (hA : A ≠ 0)
    (iso : A*A^9 + (-A*t^4)*(-A*t^13)^9 = 0) :
    t^121 = -1 := by
  apply mul_left_cancel₀ (pow_ne_zero 10 hA)
  linear_combination iso

theorem pair (A t : F) (hA : A ≠ 0) (ht : t ≠ 0) (p : (3 : F) = 0)
    (sum : 2*((A*t)*(-A*t^4)^3 + (-A*t^13)*A^3)+(A*t)^162 = 0) :
    A^158 * t^149 = 1 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hA) (pow_ne_zero 13 ht))
  linear_combination sum + (A^4*t^13)*p

theorem norm_test (A t : F) (p : (3 : F) = 0)
    (order : A^242 = 1) (u : t^121 = -1)
    (v : A^158 * t^149 = 1) : False := by
  have ha : (A^158)^121 = 1 := by
    rw [← pow_mul, show 158*121 = 242*79 by rfl, pow_mul, order, one_pow]
  have ht : (t^149)^121 = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, u, Odd.neg_pow (by exact ⟨74, rfl⟩), one_pow]
  have e := congrArg (fun x : F => x^121) v
  dsimp only at e
  rw [mul_pow, ha, ht, one_mul, one_pow] at e
  apply one_ne_zero (α := F)
  linear_combination p+e

/-- All the final coefficient relations at q=3, n=5 are incompatible. -/
theorem last_field (A t C D : F) (hA : A ≠ 0) (ht : t ≠ 0)
    (p : (3 : F) = 0) (order : A^242 = 1)
    (first : (A*t)*(A*t)^3 + C*A^3 = 0)
    (second : C*C^3 + D*(A*t)^3 = 0)
    (iso : A*A^9 + C*D^9 = 0)
    (sum : 2*((A*t)*C^3 + D*A^3)+(A*t)^162 = 0) : False := by
  obtain ⟨rfl,rfl⟩ := permanent A t C D hA ht first second
  exact norm_test A t p order (adjacent A t hA iso) (pair A t hA ht p sum)

/-- The image of a trace form φ lies in its scalar field, so the
homogeneity hypothesis holds there. -/
theorem kernel (ξ y : F) (hξ : ξ ≠ 0) (hy : y ≠ 0) (φ : F → F)
    (linear : ∀ x z, φ (-(φ x)*z) = -(φ x)*φ z) :
    (∃ x : F, x ≠ 0 ∧ x*y+ξ*φ x = 0) ↔ φ (ξ/y) = -1 := by
  constructor
  · rintro ⟨x,hx,eq⟩
    have hn : φ x ≠ 0 := fun h => by
      rw [h, mul_zero, add_zero] at eq
      exact mul_ne_zero hx hy eq
    have he : -(φ x)*(ξ/y) = x := by
      apply mul_right_cancel₀ hy
      rw [mul_assoc, div_mul_cancel₀ _ hy]
      linear_combination -eq
    have hl := linear x (ξ/y)
    rw [he] at hl
    apply mul_left_cancel₀ hn
    linear_combination hl
  · intro h
    refine ⟨ξ/y, div_ne_zero hξ hy, ?_⟩
    rw [div_mul_cancel₀ _ hy, h]
    ring

end TraceSwitching
