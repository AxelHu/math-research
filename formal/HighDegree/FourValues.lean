import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The borderline case of four split values

A primitive quadratic triple admits at most a constant factor in the
cross product of two linear syzygies. The local argument transfers the
full local degree (including one more than the different exponent)
to the smaller map.
-/

namespace HighDegree.FourValues

open Polynomial

/-- Choose as first coordinate an entry of degree at least two. -/
theorem constant_cross {K : Type*} [Field K]
    {x y z u v w a b c : K[X]}
    (primitive : ∃ l m n : K[X], l*x + m*y + n*z = 1)
    (hx : 2 ≤ x.natDegree)
    (h₁ : u*x + v*y + w*z = 0) (h₂ : a*x + b*y + c*z = 0)
    (hv : v.natDegree ≤ 1) (hw : w.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1) :
    ∃ d : K, v*c - w*b = C d * x ∧ w*a - u*c = C d * y ∧ u*b - v*a = C d * z := by
  obtain ⟨l, m, n, hp⟩ := primitive
  have hy : (v*c - w*b)*y = (w*a - u*c)*x := by
    linear_combination c*h₁ - w*h₂
  have hz : (v*c - w*b)*z = (u*b - v*a)*x := by
    linear_combination v*h₂ - b*h₁
  let t := l*(v*c - w*b) + m*(w*a - u*c) + n*(u*b - v*a)
  have ht : t*x = v*c - w*b := by
    dsimp [t]
    linear_combination (v*c - w*b)*hp - m*hy - n*hz
  have dx : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hconst : t.natDegree = 0 := by
    by_cases hzero : t = 0
    · simp [hzero]
    have dl : (v*c - w*b).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_mul_le).trans (Nat.add_le_add hv hc))
        ((natDegree_mul_le).trans (Nat.add_le_add hw hb))
    rw [← ht, natDegree_mul hzero dx] at dl
    omega
  rw [← ht, mul_right_comm] at hy hz
  exact ⟨t.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hconst,ht],
    by rw [← eq_C_of_natDegree_eq_zero hconst]; exact (mul_right_cancel₀ dx hy).symm,
    by rw [← eq_C_of_natDegree_eq_zero hconst]; exact (mul_right_cancel₀ dx hz).symm⟩

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A radial covector cannot kill both rows at a point with nonzero gradient. -/
theorem radial {u v w a b c d x y z t : R}
    (hd : d ≠ 0)
    (h₁ : v*c - w*b = d*x) (h₂ : w*a - u*c = d*y) (h₃ : u*b - v*a = d*z)
    (grad : t*x+y ≠ 0 ∨ t*y+z ≠ 0) :
    u-t*v+t^2*w ≠ 0 ∨ a-t*b+t^2*c ≠ 0 := by
  by_contra! h
  have hy : d*(t*x+y) = 0 := by
    linear_combination -t*h₁ - h₂ - c*h.1 + w*h.2
  have hz : d*(t*y+z) = 0 := by
    linear_combination -t*h₂ - h₃ + (b-t*c)*h.1 - (v-t*w)*h.2
  exact grad.elim (fun h => h ((mul_eq_zero.mp hy).resolve_left hd))
    (fun h => h ((mul_eq_zero.mp hz).resolve_left hd))

theorem remove_factor {z : R} (hp : Prime z) (m n : ℕ) {D P : R}
    (hd : ¬z^(n+1) ∣ D) (ht : z^(n+m) ∣ D*P) : z^m ∣ P := by
  induction n generalizing D with
  | zero =>
    rw [zero_add] at ht
    rw [zero_add,pow_one] at hd
    exact hp.pow_dvd_of_dvd_mul_left m hd ht
  | succ n ih =>
    by_cases h : z ∣ D
    · obtain ⟨d,rfl⟩ := h
      rw [Nat.succ_add,pow_succ',mul_assoc] at ht
      apply ih (D := d)
      · intro he
        apply hd
        rw [pow_succ']
        exact mul_dvd_mul_left _ he
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp ht
    exact dvd_trans (pow_dvd_pow z (Nat.le_add_left m (n+1)))
      (hp.pow_dvd_of_dvd_mul_left _ h ht)

/-- At a ramification point write the local degree as n+2. The denominator is
a unit there. Each coefficient of the linear combination may then be frozen
at the branch value modulo the full local degree. -/
theorem transfer {z B D a b u v u₀ v₀ : R} (hp : Prime z) (n : ℕ)
    (hb : ¬ z ∣ B) (hd : ¬ z^(n+1) ∣ D)
    (hs : z^(2*n+2) ∣ B*D*(a*u+b*v))
    (hu : z^(n+2) ∣ u-u₀) (hv : z^(n+2) ∣ v-v₀) :
    z^(n+2) ∣ a*u₀+b*v₀ := by
  rw [show 2*n+2=n+(n+2) by omega,mul_assoc] at hs
  have he := remove_factor hp (n+2) n hd (hp.pow_dvd_of_dvd_mul_left _ hb hs)
  rw [show a*u₀+b*v₀ = (a*u+b*v)-(a*(u-u₀)+b*(v-v₀)) by ring]
  exact dvd_sub he (dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b))

end HighDegree.FourValues
