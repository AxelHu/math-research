module

public import OrderedDefect.CarryLocal

@[expose] public section

/-!
# Prime-square phases

A basis vector carrying the phase exponent e represents multiplication by
exp(2π i e / p²). We use a set-theoretic lift of the standard representative
and a separate additive embedding for p-th root phases.
-/

namespace OrderedPhases.Strategy

open OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime]

/-- Lift the standard representative in the range from 0 to p - 1. -/
def phase (x : ZMod p) : ZMod (p ^ 2) := x.val

/-- The additive embedding of p-th root exponents in p²-th root exponents. -/
def scale (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨p • Int.castAddHom (ZMod (p ^ 2)), by
    simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, nsmul_eq_mul, Int.cast_natCast]
    rw [← Nat.cast_mul, ← sq, CharP.cast_eq_zero]⟩

theorem scale_int (n : ℤ) :
    scale p (n : ZMod p) = ((p : ℤ) * n : ℤ) := by
  rw [scale, ZMod.lift_coe]
  simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast]

theorem scale_eq (x : ZMod p) : scale p x = p • phase x := by
  have he := scale_int (p := p) (x.val : ℤ)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, phase, nsmul_eq_mul] using he

theorem scale_injective (p : ℕ) [Fact p.Prime] : Function.Injective (scale p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := scale_int (p := p) (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, hx, eq_comm,
    CharP.intCast_eq_zero_iff, Nat.cast_pow, sq] at h
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm := (mul_dvd_mul_iff_left hp).mp h
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_natCast, ZMod.natCast_zmod_val] at hm
  exact hm

theorem phase_carry (r s : ZMod p) :
    phase r + phase s = phase (r+s) + scale p (carry r s : ZMod p) := by
  have h := congrArg (fun n : ℤ => (n : ZMod (p ^ 2))) (digit_add r s)
  rw [scale_int]
  simpa only [phase, Int.cast_add, Int.cast_natCast] using h

end OrderedPhases.Strategy
