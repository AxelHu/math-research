import FiniteHeightDeficit.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities

/-!
The transition profile is strictly increasing and strictly concave.
We differentiate an equivalent exponential formula to avoid quotient
rules for variable real powers.
-/

noncomputable section
namespace FiniteHeightDeficit
open Real Set

variable {p q x : ℝ}

def profile (p q x : ℝ) :=
  exp (p * log (gate x) - (p - 1) * log (gate (q*x)))

theorem profile_formula (hpq : p.HolderConjugate q) (hx : 0 < x) :
    profile p q x = (1 - exp (-x)) ^ p / (1 - exp (-(q*x))) ^ (p-1) := by
  have hq := hpq.symm.pos
  have hqx := mul_pos hq hx
  have he (z : ℝ) (hz : 0 < z) : 1 - exp (-z) = gate z / exp z := by
    rw [gate,exp_neg]
    field_simp
  rw [profile,he x hx,he (q*x) hqx,Real.rpow_def_of_pos (div_pos (gate_pos hx) (exp_pos x)),
    Real.rpow_def_of_pos (div_pos (gate_pos hqx) (exp_pos (q*x))),← exp_sub,
    log_div (gate_pos hx).ne' (exp_pos _).ne',log_div (gate_pos hqx).ne' (exp_pos _).ne',
    log_exp,log_exp]
  congr 1
  linarith only [congrArg (x * ·) hpq.mul_eq_add]

def profileSlope (p q x : ℝ) :=
  p * (reciprocal x - reciprocal (q*x)) * profile p q x

theorem profile_deriv (hpq : p.HolderConjugate q) (hx : 0 < x) :
    HasDerivAt (profile p q) (profileSlope p q x) x := by
  have h := (log_gate_deriv (mul_pos hpq.symm.pos hx)).comp x
    ((hasDerivAt_id' x).const_mul q)
  have h' := ((log_gate_deriv hx).const_mul p).sub (h.const_mul (p-1))
  convert h'.exp using 1
  dsimp only [profileSlope,profile,Function.comp_apply,Pi.sub_apply]
  have hc : (p-1)*q = p := hpq.sub_one_mul_conj
  have ha : p * (reciprocal x - reciprocal (q*x)) =
      p * (1 + reciprocal x) - (p-1) * ((1 + reciprocal (q*x)) * (q*1)) := by
    linarith only [hc,congrArg (fun y : ℝ => y * reciprocal (q*x)) hc]
  rw [ha]
  ring

theorem profile_slope_pos (hpq : p.HolderConjugate q) (hx : 0 < x) :
    0 < profileSlope p q x := by
  have h := (difference_range hpq.symm.lt hx).1
  have hv : 0 < reciprocal (q*x) := inv_pos.mpr (gate_pos (mul_pos hpq.symm.pos hx))
  have hh : 0 < reciprocal x - reciprocal (q*x) := by
    unfold difference at h
    linarith only [h,mul_pos hpq.symm.sub_one_pos hv]
  exact mul_pos (mul_pos hpq.pos hh) (exp_pos _)

theorem profile_mono (hpq : p.HolderConjugate q) :
    StrictMonoOn (profile p q) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun x hx => (profile_deriv hpq hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx0 : 0 < x := interior_subset hx
  rw [(profile_deriv hpq hx0).deriv]
  exact profile_slope_pos hpq hx0

end FiniteHeightDeficit
