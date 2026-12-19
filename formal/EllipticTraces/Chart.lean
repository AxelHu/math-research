import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Units

/-! The cone calculation on a normal chart in the elliptic lifting proof.
The identities allow nilpotents. Cancellation is required only of the
coordinate cutting out the root graph. -/
namespace EllipticTraces
open Function

variable {R : Type*} [CommRing R]

def coordinate (c n u : R) (j : ℕ) : R :=
  c*u^j + (j : R)*n*u^(j-1)

@[simp] theorem start (c n u : R) : coordinate c n u 0 = c := by
  simp [coordinate]

@[simp] theorem next (c n u : R) : coordinate c n u 1 = c*u+n := by
  simp [coordinate]

theorem quadratic (c n u : R) (nilp : n^2 = 0) (i j : ℕ) :
    coordinate c n u i * coordinate c n u j = c * coordinate c n u (i+j) := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp [mul_comm]
    | succ j =>
      unfold coordinate
      rw [show i+1+(j+1)-1 = i+j+1 by omega]
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_succ, pow_add, pow_one]
      linear_combination (i+1: R)*(j+1: R)*u^i*u^j * nilp

theorem minors (c n u : R) (nilp : n^2 = 0) {i j k l : ℕ} (eq : i+j=k+l) :
    coordinate c n u i * coordinate c n u j =
      coordinate c n u k * coordinate c n u l := by
  rw [quadratic c n u nilp, quadratic c n u nilp, eq]

theorem forced {c n u : R} (nilp : n^2 = 0) (regular : Injective (c * ·))
    (s : ℕ) (y : ℕ → R) (hy : y 0 = c) (h₁ : y 1 = c*u+n)
    (cone : ∀ j, j+2 ≤ s → y 0 * y (j+2) = y 1 * y (j+1)) :
    ∀ j, j ≤ s → y j = coordinate c n u j := by
  intro j
  induction j with
  | zero => simp [hy]
  | succ j ih =>
    intro hj
    cases j with
    | zero => simp [h₁]
    | succ j =>
      apply regular
      have eq := cone j hj
      rw [hy, h₁, ih (by omega), ← next c n u, quadratic c n u nilp,
        show 1+(j+1)=j+1+1 by omega] at eq
      exact eq

/-- On the root graph of the first coordinate the next section squares to zero. -/
theorem restrict_nil {S : Type*} [CommRing S] (ev : R →+* S) {c y z : R}
    (minor : c*z = y*y) (root : ev c = 0) : ev y ^ 2 = 0 := by
  rw [pow_two, ← map_mul, ← minor, map_mul, root, zero_mul]

/-- The reversed chart has the minus sign and the exponent s−2.
Here the total degree is written as d+2. -/
theorem reverse (c n u : R) (hu : IsUnit u) (d : ℕ)
    (root : coordinate c n u (d+2) = 0) :
    -coordinate c n u (d+1) = n * u^d := by
  have eq : (coordinate c n u (d+1) + n*u^d)*u = coordinate c n u (d+2) := by
    simp only [coordinate, Nat.add_sub_cancel, show d+2-1=d+1 by omega, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, pow_succ]
    ring
  rw [root] at eq
  have h : coordinate c n u (d+1) + n*u^d = 0 := hu.mul_left_inj.mp (by rw [eq, zero_mul])
  exact neg_eq_of_add_eq_zero_right h

end EllipticTraces
