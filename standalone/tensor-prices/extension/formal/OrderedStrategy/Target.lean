module

public import OrderedStrategy.Local

@[expose] public section

/-!
# The target as a quotient of integers

All orbit corrections together sum to the total low digit modulo p.
The excess in the ordinary representatives may therefore be divided
by p before reducing the quotient to the answer group.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

/-- The carry along a full period of addition of r counts exactly r.val wraps. -/
theorem carry_sum (r : ZMod p) :
    ∑ q : ZMod p, carry r (q*r) = (r.val : ℤ) := by
  have ht : (∑ q : ZMod p, ((r + q*r).val : ℤ)) = ∑ q : ZMod p, ((q*r).val : ℤ) := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun q => ?_)
    change ((r+q*r).val : ℤ) = (((q+1)*r).val : ℤ)
    rw [add_mul, one_mul, add_comm]
  have h := sum_congr (s₁ := univ) rfl (fun (q : ZMod p) _ => digit_add r (q*r))
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    ← mul_sum, ht] at h
  rw [add_comm, add_left_cancel_iff] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h.symm

def total (f : I → ZMod p) : ZMod p := ∑ i, f i

/-- The observed high digit at a player. -/
def high (f g : I → ZMod p) (j : I × ZMod p) : ZMod p := g j.1 + j.2 * total f

theorem offset_sum (f g : I → ZMod p) :
    ∑ j : I × ZMod p, offset j.2 (f j.1) (high f g j) = total f := by
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (carry_sum (total f))
  simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  unfold offset
  rw [sum_comm]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun q _ => ?_
  rw [split_carry f g (fun i => q*g i) (total f) (q*total f) rfl]
  refine sum_congr rfl fun j _ => ?_
  simp only [piece, high, total, mul_add, mul_left_comm q j.2]

def totalOffset (f g : I → ZMod p) : ℤ :=
  ∑ j : I × ZMod p, ((offset j.2 (f j.1) (high f g j)).val : ℤ)

def numerator (f g : I → ZMod p) : ℤ := ((total f).val : ℤ) - totalOffset f g

theorem numerator_dvd (f g : I → ZMod p) : (p : ℤ) ∣ numerator f g := by
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  simp only [numerator, totalOffset, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val, offset_sum, sub_self]

def payoffInt (f g : I → ZMod p) : ℤ := numerator f g / (p : ℤ)

/-- The target in the answer group. -/
def payoff (f g : I → ZMod p) : ZMod p := payoffInt f g

theorem payoff_spec (f g : I → ZMod p) :
    (p : ℤ) * payoffInt f g = ((total f).val : ℤ) - totalOffset f g :=
  Int.mul_ediv_cancel' (numerator_dvd f g)

theorem payoff_phase (f g : I → ZMod p) :
    scale p (payoff f g) = phase (total f) -
      ∑ j : I × ZMod p, phase (offset j.2 (f j.1) (high f g j)) := by
  rw [payoff, scale_int, payoff_spec]
  simp only [totalOffset, phase, Int.cast_sub, Int.cast_sum, Int.cast_natCast]

end OrderedPhases.Strategy
