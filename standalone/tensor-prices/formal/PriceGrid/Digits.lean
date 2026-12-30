module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-!
# Reversing the digits of a cyclic primary alphabet

The arithmetic assertion used in the scan is stronger than injectivity.
Two different words cannot have perpendicular differences before and
after reversal. No ordering or subgroup has to be chosen in advance.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid

/-- Base-p digit reversal with leading zeroes retained. -/
def reverseNat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, x => reverseNat p a (x / p) + (x % p) * p ^ a

theorem reverseNat_lt {p : ℕ} (hp : 0 < p) (a x : ℕ) :
    reverseNat p a x < p ^ a := by
  induction a generalizing x with
  | zero => simp [reverseNat]
  | succ a ih =>
    rw [reverseNat, pow_succ']
    have h := Nat.mul_le_mul_right (p ^ a) (Nat.succ_le_of_lt (Nat.mod_lt x hp))
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (by have := ih (x / p); omega) h

private theorem leading {p : ℕ} (hp : 0 < p) (a x : ℕ) :
    reverseNat p (a + 1) x / p ^ a = x % p := by
  rw [reverseNat, Nat.add_mul_div_right _ _ (pow_pos hp a),
    Nat.div_eq_of_lt (reverseNat_lt hp a _), zero_add]

/-- If the low digits agree, remove them. Otherwise the first difference
is prime to p, so the entire reversed words and hence the low digits agree. -/
theorem reverseNat_separates {p : ℕ} (hp : p.Prime) (a x y : ℕ)
    (hx : x < p ^ a) (hy : y < p ^ a)
    (h : (p : ℤ) ^ a ∣ ((x : ℤ) - y) *
      ((reverseNat p a x : ℤ) - reverseNat p a y)) : x = y := by
  induction a generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ a ih =>
    have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    have hm : x % p = y % p := by
      by_contra hn
      have hd : ¬(p : ℤ) ∣ (x : ℤ) - y := by
        intro he
        exact hn (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr he)).symm
      have hc := hp'.pow_dvd_of_dvd_mul_left _ hd h
      rw [← Int.natCast_pow] at hc
      have he := (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hc)).eq_of_lt_of_lt
        (reverseNat_lt hp.pos _ _) (reverseNat_lt hp.pos _ _)
      apply hn
      rw [← leading hp.pos a x, ← leading hp.pos a y, he]
    have hx' := Nat.mod_add_div x p
    have hy' := Nat.mod_add_div y p
    have he : (x : ℤ) - y = p * (((x / p : ℕ) : ℤ) - (y / p : ℕ)) := by
      have ex : (x : ℤ) = (x % p : ℕ) + (p : ℤ) * (x / p : ℕ) := by exact_mod_cast hx'.symm
      have ey : (y : ℤ) = (y % p : ℕ) + (p : ℤ) * (y / p : ℕ) := by exact_mod_cast hy'.symm
      rw [ex, ey, hm]
      ring
    rw [pow_succ', he, reverseNat, reverseNat, hm, Int.natCast_add,
      Int.natCast_add, add_sub_add_right_eq_sub, mul_assoc] at h
    rw [pow_succ'] at hx hy
    have hq := ih _ _ (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
      ((mul_dvd_mul_iff_left hp'.ne_zero).mp h)
    rw [hm, hq] at hx'
    exact hx'.symm.trans hy'

variable {p a : ℕ} [Fact p.Prime]

/-- Permutation of the cyclic alphabet, given by digit reversal. -/
def rev (x : ZMod (p ^ a)) : ZMod (p ^ a) := reverseNat p a x.val

theorem rev_separates (x y : ZMod (p ^ a))
    (h : (x - y) * (rev x - rev y) = 0) : x = y := by
  have h' : ((p ^ a : ℕ) : ℤ) ∣ ((x.val : ℤ) - y.val) *
      ((reverseNat p a x.val : ℤ) - reverseNat p a y.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, rev] using h
  rw [Int.natCast_pow] at h'
  have hv := reverseNat_separates (Fact.out : p.Prime) a _ _ x.val_lt y.val_lt h'
  simpa using congrArg (fun u : ℕ => (u : ZMod (p ^ a))) hv

theorem rev_bijective : Function.Bijective (rev (p := p) (a := a)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  apply rev_separates
  rw [h, sub_self, mul_zero]

/-- A coordinate character table with a transversal row ordering. -/
structure Port (A : Type) [AddCommGroup A] where
  row : A → AddChar A ℂ
  separates : ∀ x y, row x (x - y) = row y (x - y) → x = y

/-- The single fixed ordering used for all directions. -/
def cyclicPort (p a : ℕ) [Fact p.Prime] : Port (ZMod (p ^ a)) where
  row x := ZMod.stdAddChar.mulShift (rev x)
  separates x y h := by
    simp only [AddChar.mulShift_apply, ZMod.injective_stdAddChar.eq_iff] at h
    apply rev_separates
    rw [mul_comm, sub_mul, h, sub_self]

end PhasePrices.Grid
