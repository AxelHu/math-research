module
public import CommutingLifts.EndpointFusionLastPower

/-!
# Highest bidegrees in the translated current coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Polar

variable {R : Type*} [CommRing R]

/-- A product of a geometric series in each variable supplies the
distinguished term of the polar pairing. -/
theorem resolvent (x y z h k : R) (hh : (1-z*x)*h = 1) (hk : (1-z*y)*k = 1) :
    h-k = (x-y)*(z*h*k) := by
  calc
    h-k = h*((1-z*y)*k)-((1-z*x)*h)*k := by rw [hh,hk,mul_one,one_mul]
    _ = _ := by ring

/-- Work in the two slots after incidence and the two cross
normalizations. The four q's are the divided differences. -/
theorem pairing (x y z h k t a b c d : R)
    (hh : (1-z*x)*h = 1) (hk : (1-z*y)*k = 1) :
    (x-y)*a + t*h*((x-y)*b+1) - t*k*((x-y)*c+1) - t^2*h*k*((x-y)*d) =
      (x-y)*(a + t*(z*h*k+h*b-k*c)-t^2*h*k*d) := by
  calc
    _ = (x-y)*(a+t*h*b-t*k*c-t^2*h*k*d)+t*(h-k) := by ring
    _ = _ := by rw [resolvent x y z h k hh hk]; ring

/-- Row subtraction, with the already removed small-block rows omitted. -/
def row (z : R) (v : ℕ → R) (i : ℕ) := ∑ a ∈ range (i+1), z^(i-a)*v a

theorem row_sub (z : R) (v : ℕ → R) (i : ℕ) :
    row z v (i+1) - z*row z v i = v (i+1) := by
  unfold row
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_sum]
  have he : (∑ a ∈ range (i+1), z^(i+1-a)*v a) =
      ∑ a ∈ range (i+1), z*(z^(i-a)*v a) := by
    apply sum_congr rfl
    intro a ha
    have h : a ≤ i := by simpa using ha
    rw [show i+1-a = i-a+1 by omega, pow_succ', mul_assoc]
  rw [he, add_sub_cancel_left]

/-- Each terminal determinant is a sum of bidegrees (w,z).
In positive w-degree its total degree is at most r. -/
def Volume (r a b : ℕ) : Prop := (a = 0 → b = 0) ∧ a+b ≤ r

theorem volume_loss {r a b : ℕ} (hr : 1 ≤ r) (h : Volume r a b) :
    b ≤ (r-1)*a ∧ (2 ≤ a → b+r ≤ (r-1)*a) := by
  obtain ⟨h₀, h₁⟩ := h
  by_cases ha : 2 ≤ a
  · have := Nat.mul_le_mul_left (r-1) ha
    omega
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;> simp_all
  omega

theorem outside {r d u a b : ℕ} (hd : u+d < r)
    (ha : b ≤ (d-1)*a) (hd' : 1 ≤ d) :
    b ≤ (r-1)*a ∧ (1 ≤ a → b+(r-d) ≤ (r-1)*a) := by
  constructor
  · exact le_trans ha (Nat.mul_le_mul_right _ (by omega))
  · intro h
    have he : r-1 = d-1+(r-d) := by omega
    rw [he, add_mul]
    have := Nat.mul_le_mul_left (r-d) h
    omega

end Polar

end EndpointFusion

end
end CommutingLifts
