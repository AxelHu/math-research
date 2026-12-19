import PeakCoeff.Digits.DigitLaw

/-! Angular notation bridges the positive characteristic-function
convention and the negative Fourier transform in the paper. -/

noncomputable section
namespace PeakDigits
open Real

def cis (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re x

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_neg (x : ℝ) : cis (-x) = (starRingEnd ℂ) (cis x) := by
  rw [cis,cis,←Complex.exp_conj,Complex.ofReal_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring_nf

theorem cis_pow (x : ℝ) (m : ℕ) : cis x^m = cis (m*x) := by
  rw [cis,cis,←Complex.exp_nat_mul, Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem cis_continuous : Continuous cis := by unfold cis; fun_prop

theorem cis_pair (x : ℝ) :
    cis x + cis (-x) = ((2*cos x:ℝ):ℂ) := by
  rw [cis_neg,Complex.add_conj,cis_re]

theorem mask_half (x : ℝ) :
    mask (1/2) x = (cos (π*x):ℂ)*cis (π*x) := by
  let y := π*x
  have he := congrArg (fun z : ℂ => z*cis y) (cis_pair y)
  dsimp only at he
  rw [add_mul,←cis_add,←cis_add,neg_add_cancel,cis_zero,Complex.ofReal_mul] at he
  rw [mask,phase_exponential,show 2*π*x=y+y by unfold y; ring]
  change (1-((1/2:ℝ):ℂ))+((1/2:ℝ):ℂ)*cis (y+y) = (cos y:ℂ)*cis y
  push_cast at he ⊢
  linear_combination he/2

end PeakDigits
