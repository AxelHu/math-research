import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
The finite incidence test and degree inequalities in Eight planes,
and the rank-deficient step of the Wronskian argument. This file
does not formalize the geometry or specialization to the residue field.
-/
namespace EightPlanes

/-- In F₇, the critical-point test in signed coordinates is that
all four original entries are nonzero. -/
def critical (a b c : ℕ) : Bool :=
  (a+b+c)%7 != 0 && (a+6*b+6*c)%7 != 0 &&
  (6*a+b+6*c)%7 != 0 && (6*a+6*b+c)%7 != 0

def value (a b c : ℕ) : ℕ :=
  a*b*c*(a^4+b^4+c^4+a^2*b^2+b^2*c^2+c^2*a^2)%7

def incidences (m a b c z : ℕ) : ℕ :=
  (if m*(a+b+c)%7 = z then 1 else 0) +
  (if m*(a+6*b+6*c)%7 = z then 1 else 0) +
  (if m*(6*a+b+6*c)%7 = z then 1 else 0) +
  (if m*(6*a+6*b+c)%7 = z then 1 else 0)

set_option maxHeartbeats 1000000 in
theorem covering : ∀ i j k : Fin 7,
    let a := i.val
    let b := j.val
    let c := k.val
    let z := value a b c
    critical a b c = true →
    incidences 1 a b c z + incidences 3 a b c z = if z = 0 then 0 else 3 := by
  decide +kernel

/-- Representatives in the chart a=1: the two counts are taken
before dividing by the size four of each sign orbit of planes. -/
def count (m : ℕ) : ℕ :=
  ((List.range 7).map fun b ↦ ((List.range 7).map fun c ↦
    if critical 1 b c then incidences m 1 b c (value 1 b c) else 0).sum).sum

theorem counts : count 1 = 24 ∧ count 3 = 24 := by decide +kernel

/-- Three noncollinear nodes on each representative section. -/
theorem first_triple :
    value 1 6 6 = 6 ∧ value 6 1 6 = 6 ∧ value 6 6 1 = 6 ∧
    (1+6+6)%7 = 6 ∧ critical 1 6 6 ∧ critical 6 1 6 ∧ critical 6 6 1 ∧
    ((1:ℤ)*(1-6*6)-6*(6-6*6)+6*(6*6-6))%7 ≠ 0 := by decide

theorem second_triple :
    value 1 6 4 = 5 ∧ value 6 1 4 = 5 ∧ value 4 1 6 = 5 ∧
    (3*(1+6+4))%7 = 5 ∧ critical 1 6 4 ∧ critical 6 1 4 ∧ critical 4 1 6 ∧
    ((1:ℤ)*(6-4)-6*(6*6-4*4)+4*(6-4))%7 ≠ 0 := by decide

theorem node_bound (b : ℤ) (hb : 1 ≤ b) (hb' : b ≤ 6)
    (hc : b * (7-b) ≤ 6) : b = 1 ∨ b = 6 := by
  have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The degree comparison for the tangent map; m is the total
order of the pullback of the plane point ideals. -/
theorem branches (h g r m J : ℤ)
    (tangent : 2*h + 2*g - 2 - r = 6*h - m)
    (local_order : m - J ≤ r) : 4*h + 2 - 2*g ≤ J := by omega

theorem genus (h g J u : ℤ)
    (lower : 4*h + 2 - 2*g ≤ J) (atZero : J-u ≤ h)
    (cover : 3*u ≤ 8*h) : h ≤ 3*(2*g-2) := by omega

/-- Differentiate a relation with logarithmic derivatives 1,u,v,0
three times; all four are constants for the chosen derivation.
The first and last entries are nonzero. -/
theorem pairs {K : Type*} [Field K] (a b c d u v : K)
    (ha : a ≠ 0) (hd : d ≠ 0)
    (e₀ : a+b+c+d = 0)
    (e₁ : a+u*b+v*c = 0)
    (e₂ : a+u^2*b+v^2*c = 0)
    (e₃ : a+u^3*b+v^3*c = 0) :
    (a+b = 0 ∧ c+d = 0) ∨ (a+c = 0 ∧ b+d = 0) := by
  have h₁ : (1-u)*(1-v)*a = 0 := by
    linear_combination e₃ - (u+v)*e₂ + u*v*e₁
  have h₀ : u*v*d = 0 := by
    linear_combination u*v * e₀ - (u*v+u+v)*e₁ + (u+v+1)*e₂ - e₃
  have h := (mul_eq_zero.mp h₁).resolve_right ha
  have h' := (mul_eq_zero.mp h₀).resolve_right hd
  rcases mul_eq_zero.mp h' with rfl | rfl
  · have hv := (mul_eq_zero.mp h).resolve_left (by simp)
    rw [← sub_eq_zero.mp hv] at e₁
    right
    constructor
    · linear_combination e₁
    · linear_combination e₀ - e₁
  · have hu := (mul_eq_zero.mp h).resolve_right (by simp)
    rw [← sub_eq_zero.mp hu] at e₁
    left
    constructor
    · linear_combination e₁
    · linear_combination e₀ - e₁

/-- Removal of the diagonal from a syzygy, with the relation on
the seventh powers supplied as a hypothesis. -/
theorem diagonal {K : Type*} [Field K] (a b c d u v w z : K)
    (hs : a^7 + b^7 + c^7 + d^7 = 0)
    (ht : a^6*u + b^6*v + c^6*w + d^6*z = 0) :
    a^7*((u*d-z*a)*b*c) + b^7*((v*d-z*b)*a*c) +
      c^7*((w*d-z*c)*a*b) = 0 := by
  linear_combination a*b*c*d*ht - a*b*c*z*hs

theorem degree_classes (k j t : ℤ) (hk : k = 2 ∨ k = 3)
    (hj : 0 ≤ j) (h : 7*t + j ≤ 4*k-1) :
    t ≤ 1 ∧ (k = 2 → 0 < j → t ≤ 0) ∧ (4 < j → t ≤ 0) := by omega

theorem cubic_order (q m n : ℤ) (hm : m ≤ q) (hn : n ≤ q)
    (h : 7+q ≤ 5+m+n) : 2 ≤ m ∧ 2 ≤ n := by omega

theorem general_order (p k q m n : ℤ) (hk : 2*k ≤ p-1)
    (hm : m ≤ q) (hn : n ≤ q)
    (h : p+q ≤ 2*k-1+m+n) :
    2 ≤ m ∧ 2 ≤ n := by omega

end EightPlanes
