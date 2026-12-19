import PeakCoeff.CosineExpansion

/-! Absolute Fourier expansion at two consecutive times. -/

noncomputable section
namespace PeakCoeff
open Complex

theorem wave_pair (j b : ℤ) (x ω : ℝ) :
    wave (j-3*b) (x+ω) * wave b (3*x+ω) = phasePair j b ω * wave j x := by
  unfold wave phasePair
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cosine_norm {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun j : ℤ => ‖(cosineCoeff t j : ℂ) * wave j x‖) := by
  refine (cosineCoeff_summable ht).congr (fun j => ?_)
  rw [norm_mul, wave_norm, mul_one, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (cosineCoeff_pos ht j)]

theorem shiftedPair_zero (c : ℤ → ℝ) (j : ℤ) :
    shiftedPair c 0 j = (positivePair c j : ℂ) := by
  simp only [shiftedPair,positivePair,Complex.ofReal_tsum,twoStepTerm,Complex.real_smul,
    phasePair,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]

theorem shiftedPair_norm_le {t : ℝ} (ht : 0 < t) (ω : ℝ) (j : ℤ) :
    ‖shiftedPair (cosineCoeff t) ω j‖ ≤ positivePair (cosineCoeff t) j := by
  have hn (b : ℤ) :
      ‖twoStepTerm (cosineCoeff t) ω j b‖ = cosineCoeff t (j-3*b)*cosineCoeff t b := by
    rw [twoStepTerm,Complex.real_smul,norm_mul,phasePair_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos (cosineCoeff_pos ht _) (cosineCoeff_pos ht _))]
  have hs : Summable (fun b => ‖twoStepTerm (cosineCoeff t) ω j b‖) := by
    simp only [hn]
    exact (pair_summable _ (cosineCoeff_pos ht) (cosineCoeff_summable ht)).2 j
  simpa only [hn,positivePair] using norm_tsum_le_tsum_norm hs

theorem shiftedPair_norm_sum {t : ℝ} (ht : 0 < t) (ω : ℝ) :
    Summable (fun j => ‖shiftedPair (cosineCoeff t) ω j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (shiftedPair_norm_le ht ω)
    (pair_summable _ (cosineCoeff_pos ht) (cosineCoeff_summable ht)).1

def twoLayer (t ω x : ℝ) : ℝ :=
  Real.exp (2*t*Real.cos (x+ω)) * Real.exp (2*t*Real.cos (3*x+ω))

theorem twoLayer_expansion {t : ℝ} (ht : 0 < t) (ω x : ℝ) :
    HasSum (fun j => shiftedPair (cosineCoeff t) ω j * wave j x)
      (twoLayer t ω x : ℂ) := by
  have h := (cosine_expansion ht (x+ω)).mul (cosine_expansion ht (3*x+ω))
    (summable_mul_of_summable_norm
      (f:=fun j : ℤ => (cosineCoeff t j : ℂ) * wave j (x+ω))
      (g:=fun j : ℤ => (cosineCoeff t j : ℂ) * wave j (3*x+ω))
      (cosine_norm ht (x+ω)) (cosine_norm ht (3*x+ω)))
  unfold twoLayer
  rw [Complex.ofReal_mul]
  have he := pairEquiv.hasSum_iff.mpr h
  refine he.prod_fiberwise (fun j => ?_)
  have hj := he.summable.prod_factor j
  convert hj.hasSum using 1
  symm
  rw [shiftedPair, ← tsum_mul_right]
  refine tsum_congr (fun b => ?_)
  change (cosineCoeff t (j-3*b) : ℂ) * wave (j-3*b) (x+ω) *
    ((cosineCoeff t b : ℂ) * wave b (3*x+ω)) = _
  rw [mul_mul_mul_comm, wave_pair,twoStepTerm,Complex.real_smul,Complex.ofReal_mul]
  ring

end PeakCoeff
