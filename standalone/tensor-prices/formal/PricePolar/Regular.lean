module

public import PricePolar.Mass
public import PricePolar.Cyclic

/-! The Teichmüller eigenvector is regular on zero-mass cyclic tables. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]


theorem theta_cancel {x : Cyclic p} (hx : x ∈ aug ℤ_[p] (ZMod p))
    (he : x * theta p = 0) : x = 0 := by
  rw [theta_factor, mul_left_comm] at he
  have hz : x * step ℤ_[p] (1 : ZMod p) = 0 :=
    quotientFactor_unit.mul_right_eq_zero.mp he
  rw [step,mul_sub,mul_one,sub_eq_zero] at hz
  have hi (t : ZMod p) : x * pt ℤ_[p] t = x := by
    have hh (n : ℕ) : x * pt ℤ_[p] (n : ZMod p) = x := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,pt_sum,← mul_assoc,ih,hz]
    simpa using hh t.val
  have hc := kill_mass hx
  rw [mass,Finset.mul_sum] at hc
  simp only [hi,Finset.sum_const,Finset.card_univ,ZMod.card] at hc
  exact (smul_eq_zero.mp hc).resolve_left hp.out.ne_zero

theorem theta_cancel_pow {x : Cyclic p} (hx : x ∈ aug ℤ_[p] (ZMod p))
    {d : ℕ} (he : x * theta p ^ d = 0) : x = 0 := by
  induction d with
  | zero => simpa using he
  | succ d ih =>
    rw [pow_succ,← mul_assoc] at he
    apply ih
    exact theta_cancel ((aug _ _).mul_mem_right _ hx) he

def reciprocal (p : ℕ) [Fact p.Prime] : Cyclic p :=
  ↑(quotientFactor_unit (p := p)).unit⁻¹

theorem factor_inverse : reciprocal p * quotientFactor p = 1 :=
  (quotientFactor_unit (p := p)).unit.inv_val

theorem step_factor [Module (ZMod p) G] (v : G) :
    step ℤ_[p] v = push ℤ_[p] (ray (p := p) v) (reciprocal p) *
      push ℤ_[p] (ray (p := p) v) (theta p) := by
  rw [← map_mul,theta_factor,← mul_assoc,factor_inverse,one_mul,push_step,ray_apply,one_smul]

end PhasePrices.Polar
