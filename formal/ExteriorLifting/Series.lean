import ExteriorLifting.Variation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! Odd formal series, with the variable counting pairs of exterior degrees. -/
open ExteriorAlgebra PowerSeries Finset

namespace ExteriorLifting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {m n : ℕ} {x y : ExteriorAlgebra R M}

theorem even_central (hn : Even n) (hx : x ∈ part R M n) (y : ExteriorAlgebra R M) :
    x * y = y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => exact (Algebra.commutes ..).symm
  | ι v => exact commute_even v hn hx
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

theorem odd_sign (hn : Odd n) (hx : x ∈ part R M n) (hy : y ∈ part R M m) :
    x * y = (-1 : ExteriorAlgebra R M)^m * (y * x) := by
  induction m generalizing y with
  | zero =>
    unfold part exteriorPower at hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [pow_zero, one_mul, Algebra.commutes]
  | succ m ih =>
    unfold part exteriorPower at hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on
      (C := fun z => x * z = (-1 : ExteriorAlgebra R M)^(m+1) * (z * x)) hy ?_ ?_
    · rintro _ ⟨u, rfl⟩ z hz
      rw [← mul_assoc, anticommute_odd u hn hx, neg_mul, mul_assoc, ih hz]
      rcases neg_one_pow_eq_or (ExteriorAlgebra R M) m with h | h <;>
        simp only [pow_succ, h, one_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
    intro a b ha hb
    rw [mul_add, add_mul, ha, hb, mul_add]

theorem odd_swap (hn : Odd n) (hm : Odd m) (hx : x ∈ part R M n) (hy : y ∈ part R M m) :
    x * y = -(y * x) := by rw [odd_sign hn hx hy, hm.neg_one_pow, neg_one_mul]

theorem prod_mem (hx : x ∈ part R M m) (hy : y ∈ part R M n) :
    x * y ∈ part R M (m+n) := by
  rw [part, exteriorPower, pow_add]
  exact Submodule.mul_mem_mul hx hy

abbrev Series (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :=
  PowerSeries (ExteriorAlgebra R M)

def GradedSeries (a : ℕ) (f : Series R M) : Prop :=
  ∀ n, coeff n f ∈ part R M (2*n + a)

variable {f g : Series R M} {a b : ℕ}

theorem GradedSeries.mul (hf : GradedSeries a f) (hg : GradedSeries b g) :
    GradedSeries (a + b) (f * g) := by
  intro i
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  have he := mem_antidiagonal.mp hp
  have ht : 2 * i + (a + b) = 2 * p.1 + a + (2 * p.2 + b) := by omega
  rw [ht]
  exact prod_mem (hf p.1) (hg p.2)

theorem GradedSeries.central (hf : GradedSeries a f) (ha : Even a)
    (g : Series R M) : f * g = g * f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun p => coeff p.1 g * coeff p.2 f)]
  exact sum_congr rfl fun p _ => even_central ((even_two_mul p.1).add ha) (hf p.1) _

theorem GradedSeries.swap (hf : GradedSeries 1 f) (hg : GradedSeries 1 g) :
    f * g = -(g * f) := by
  apply PowerSeries.ext
  intro n
  rw [map_neg, coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun p => coeff p.1 g * coeff p.2 f), ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun p _ => odd_swap ⟨p.1, rfl⟩ ⟨p.2, rfl⟩ (hf p.1) (hg p.2)

theorem cancel_double (half : ∃ b : R, b + b = 1) (h : x + x = 0) : x = 0 := by
  obtain ⟨r, hr⟩ := half
  have he := congrArg (fun u => r • u) h
  simpa only [smul_add, smul_zero, ← add_smul, hr, one_smul] using he

theorem GradedSeries.square_zero (hf : GradedSeries 1 f) (half : ∃ b : R, b + b = 1) :
    f * f = 0 := by
  have hz := eq_neg_iff_add_eq_zero.mp (hf.swap hf)
  apply PowerSeries.ext
  intro n
  have h := congrArg (coeff n) hz
  rw [map_add, map_zero] at h
  rw [map_zero]
  exact cancel_double half h

theorem GradedSeries.product_zero (hf : GradedSeries 1 f) (hg : GradedSeries 1 g)
    (half : ∃ b : R, b + b = 1) : f * g * (f * g) = 0 := by
  have hh := (hf.mul hg).central ⟨1, rfl⟩ f
  rw [← mul_assoc, hh, ← mul_assoc, hf.square_zero half, zero_mul, zero_mul]

end ExteriorLifting
