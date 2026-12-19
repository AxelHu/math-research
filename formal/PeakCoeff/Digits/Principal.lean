import PeakCoeff.Digits.Calibration
import PeakCoeff.Digits.HalfPhase

/-! Principal-angle coordinates and the real orbit with unwrapped
phase. No exceptional convention at ±π is required by the inequality. -/

noncomputable section
namespace PeakDigits
open Real Set

def winding (x : ℝ) := round (x/(2*π))
def principal (x : ℝ) := x - (winding x:ℝ)*(2*π)
def orbit (s m n : ℕ) (x : ℝ) := (s:ℝ)^n*x - m*angle s

theorem principal_mem (x : ℝ) : |principal x|≤π := by
  have h : |x/(2*π)-(winding x:ℝ)|≤1/2 := abs_sub_round _
  rw [div_sub' (by positivity : 2*π≠0),abs_div,abs_of_pos
    (by positivity : 0<2*π),div_le_iff₀ (by positivity : 0<2*π)] at h
  rw [principal,mul_comm]
  linarith

theorem principal_small {x : ℝ} (h : |x|<π) : principal x=x := by
  have hh : |x/(2*π)|<1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*π),div_lt_iff₀ (by positivity : 0<2*π)]
    linarith
  have he : winding x=0 := round_eq_zero_iff.2 ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2⟩
  simp [principal,he]

theorem principal_congr (x : ℝ) (k : ℤ) : principal (x+(k:ℝ)*(2*π))=principal x := by
  have he : winding (x+(k:ℝ)*(2*π)) = winding x + k := by
    unfold winding
    rw [add_div,mul_div_cancel_right₀ _ (by positivity : 2*π≠0),round_add_intCast]
  rw [principal,he,Int.cast_add,principal]
  ring

theorem principal_cos (x δ : ℝ) : cos (principal x+δ) = cos (x+δ) := by
  rw [principal,sub_add_eq_add_sub,Real.cos_sub_int_mul_two_pi]

theorem orbit_step {s : ℕ} (hs : 3≤s) (m n : ℕ) (x : ℝ) :
    orbit s m (n+1) x = (s:ℝ)*orbit s m n x + m*π := by
  have he : angle s*((s:ℝ)-1)=π :=
    div_mul_cancel₀ _ (by linarith [real_base hs] : (s:ℝ)-1≠0)
  unfold orbit
  rw [pow_succ]
  linear_combination (m:ℝ)*he

theorem principal_odd {s m : ℕ} (hs : 3≤s) (hm : Odd m) (n : ℕ) (x : ℝ) :
    π≤|(s:ℝ)*principal (orbit s m n x)-principal (orbit s m (n+1) x)| := by
  let k : ℤ := 2*(winding (orbit s m (n+1) x)-(s:ℤ)*winding (orbit s m n x))-(m:ℤ)
  have hk : k≠0 := by
    obtain ⟨u,hu⟩ := hm
    unfold k
    omega
  have he : (s:ℝ)*principal (orbit s m n x)-principal (orbit s m (n+1) x) = (k:ℝ)*π := by
    unfold principal k
    push_cast
    rw [orbit_step hs]
    ring
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [he,abs_mul,abs_of_pos pi_pos]
  exact le_mul_of_one_le_left pi_pos.le h1

theorem next_angle {s : ℕ} (hs : 3≤s) (m n : ℕ) (x : ℝ) :
    principal (orbit s m (n+1) x) =
      principal (s*principal (orbit s m n x) + m*π) := by
  rw [orbit_step hs]
  conv_rhs =>
    arg 1
    lhs
    rhs
    unfold principal
  rw [show (s:ℝ)*(orbit s m n x-(winding (orbit s m n x):ℝ)*(2*π)) + (m:ℝ)*π =
      ((s:ℝ)*orbit s m n x + m*π) +
      ((-(s:ℤ)*winding (orbit s m n x):ℤ):ℝ)*(2*π) by push_cast; ring, principal_congr]

end PeakDigits
