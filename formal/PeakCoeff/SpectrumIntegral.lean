import PeakCoeff.WaveWords
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration over the circle retains precisely the balanced words.
The powers of nine enter through the change to pairs of consecutive times. -/

noncomputable section
namespace PeakCoeff
open Complex MeasureTheory Finset

theorem wave_orthogonality (j : ℤ) :
    (∫ x in Set.Ioc (0:ℝ) 1, wave j (2*Real.pi*x)) = if j=0 then (1:ℂ) else 0 := by
  by_cases hj : j = 0
  · simp [hj,wave,Real.volume_real_Ioc]
  rw [if_neg hj, ← intervalIntegral.integral_of_le zero_le_one]
  let c := (j:ℂ)*(2*Real.pi*Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast hj)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have h (x : ℝ) : wave j (2*Real.pi*x) = Complex.exp (c*x) := by
    unfold wave c
    congr 1
    push_cast
    ring
  simp only [h]
  rw [integral_exp_mul_complex hc,Complex.ofReal_one,Complex.ofReal_zero,mul_one,
    mul_zero,Complex.exp_zero]
  simp only [c,Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

def blockIntegral (t ω : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, layers t ω n (2*Real.pi*x)

theorem block_integral_spectrum {t : ℝ} (ht : 0 < t) (ω : ℝ) (n : ℕ) :
    (blockIntegral t ω n : ℂ) = twistedSpectrumSum (cosineCoeff t) ω n := by
  let f (a : Fin n → ℤ) (x : ℝ) := wordCoeff t ω a * wave (wordIndex a) (2*Real.pi*x)
  have hi (a : Fin n → ℤ) : IntegrableOn (f a) (Set.Ioc 0 1) := by
    have hc : Continuous (f a) := by unfold f wave; fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable (fun a : Fin n → ℤ => ∫ x in Set.Ioc (0:ℝ) 1, ‖f a x‖) := by
    refine (wordCoeff_norm_sum ht ω n).congr (fun a => ?_)
    simp [f,wave_norm,Real.volume_real_Ioc]
  have he (x : ℝ) : (layers t ω n (2*Real.pi*x) : ℂ) = ∑' a : Fin n → ℤ, f a x :=
    (layers_expansion ht ω n (2*Real.pi*x)).tsum_eq.symm
  unfold blockIntegral
  rw [← intervalIntegral.integral_ofReal,intervalIntegral.integral_of_le zero_le_one]
  simp only [he]
  rw [← integral_tsum_of_summable_integral_norm (F:=f) hi hs]
  have hj (a : Fin n → ℤ) : (∫ x in Set.Ioc (0:ℝ) 1, f a x) =
      wordCoeff t ω a * (if wordIndex a = 0 then (1:ℂ) else 0) := by
    unfold f
    rw [← wave_orthogonality]
    exact MeasureTheory.integral_const_mul (wordCoeff t ω a)
      (fun x : ℝ => wave (wordIndex a) (2*Real.pi*x))
  simp only [hj]
  rw [← tsum_subtype_eq_of_support_subset (s:=balanced n)]
  · refine tsum_congr (fun a => ?_)
    have ha : wordIndex a.val = 0 := a.property
    rw [if_pos ha,mul_one]
    rfl
  · intro a ha
    change wordIndex a = 0
    by_contra hn
    exact ha (by simp only [if_neg hn,mul_zero])

theorem block_integral_untwisted {t : ℝ} (ht : 0 < t) (n : ℕ) :
    blockIntegral t 0 n = spectrumSum (cosineCoeff t) n := by
  apply Complex.ofReal_injective
  rw [block_integral_spectrum ht]
  simp only [twistedSpectrumSum,spectrumSum,Complex.ofReal_tsum,Complex.ofReal_prod,
    shiftedPair_zero]

theorem block_integral_strict {t : ℝ} (ht : 0 < t) {ω : ℝ}
    (hw : ∀ b : ℤ, ω ≠ b * Real.pi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      blockIntegral t ω n ≤ 2*ρ^n*blockIntegral t 0 n := by
  obtain ⟨ρ,hp,hq,h⟩ := ternary_spectrum_strict _ (cosineCoeff_pos ht)
    (cosineCoeff_summable ht) (cosineCoeff_zero ht) hw
  refine ⟨ρ,hp,hq,fun n => ?_⟩
  have H := h n
  rw [← block_integral_spectrum ht,Complex.norm_real,Real.norm_eq_abs] at H
  rw [block_integral_untwisted ht]
  exact (le_abs_self _).trans H

end PeakCoeff
