module
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Leading coefficient ideals and descent of monic divisibility across one deletion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

open Polynomial Finset

namespace Step

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients that can be lowered at the power x^k. We need neither
injectivity nor a map back out of the resulting quotient. -/
def lead (f : R →+* S) (x : S) (k : ℕ) : Ideal R where
  carrier := {a | ∃ b : ℕ → R, f a * x^k = ∑ i ∈ range k, f (b i) * x^i}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨fun i => b i + b' i, by simp only [map_add, add_mul, sum_add_distrib, hb, hb']⟩
  smul_mem' := by
    rintro a c ⟨b, hb⟩
    exact ⟨fun i => a * b i, by simp only [smul_eq_mul, map_mul, mul_assoc, hb, mul_sum]⟩

abbrev reduce (f : R →+* S) (x : S) (k : ℕ) := Ideal.Quotient.mk (lead f x k)

variable {f : R →+* S} {x : S} {k : ℕ} {a b : R}

theorem killed (h : f a = 0) : reduce f x k a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ⟨fun _ => 0, by simp [h]⟩

theorem linear (hk : 0 < k) (h : f a * x = f b) : reduce f x k a = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨fun i => if i = m then b else 0, ?_⟩
  rw [sum_range_succ, pow_succ', ← mul_assoc, h]
  have hs : ∑ i ∈ range m, f (if i = m then b else 0) * x^i = 0 :=
    sum_eq_zero fun i hi => by simp [(mem_range.mp hi).ne]
  simp [hs]

variable {D P : R[X]}

theorem descend (x : S) (k : ℕ) (hD : D.Monic) (h : D.map f ∣ P.map f) :
    D.map (reduce f x k) ∣ P.map (reduce f x k) := by
  rw [← modByMonic_eq_zero_iff_dvd (hD.map _), ← map_modByMonic _ hD] at h ⊢
  ext i
  rw [coeff_map, coeff_zero]
  apply killed
  rw [← coeff_map, h, coeff_zero]

/-- If the removed factor hides an obstruction, positive exponent forces
the coefficient of x in the remainder to vanish. -/
theorem strip (hk : 0 < k) (hD : D.Monic)
    (h : D.map f ∣ (X - C x) * P.map f) :
    D.map (reduce f x k) ∣ P.map (reduce f x k) := by
  rw [← modByMonic_eq_zero_iff_dvd (hD.map _), ← map_modByMonic _ hD]
  rw [← modByMonic_eq_zero_iff_dvd (hD.map _), sub_mul, sub_modByMonic,
    C_mul', smul_modByMonic, sub_eq_zero, smul_eq_C_mul] at h
  ext i
  rw [coeff_map, coeff_zero]
  apply linear (b := ((X * P) %ₘ D).coeff i) hk
  rw [← coeff_map, ← coeff_map, map_modByMonic _ hD, map_modByMonic _ hD, Polynomial.map_mul,
    map_X, h, coeff_C_mul, mul_comm]

end Step

end ThreeLane

end
end CommutingLifts
