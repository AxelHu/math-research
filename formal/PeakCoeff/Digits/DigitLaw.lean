import PeakCoeff.Digits.DigitMask
import PeakFlat.ActualMeshRate

/-! From a two-map self-similar probability to the digit recurrence.
We use the positive characteristic-function convention of PeakFlat. -/

noncomputable section
namespace PeakDigits
open Real MeasureTheory PeakFlat.ActualFourierLaw Filter Topology
open scoped ENNReal

structure Law (s : ℕ) (p : ℝ) (ν : Measure ℝ) : Prop where
  base : 3≤s
  positive : 0<p
  less : p<1
  selfSimilar : ν = ENNReal.ofReal (1-p) • ν.map (fun x => x/(s:ℝ))
    + ENNReal.ofReal p • ν.map (fun x => (x+1)/(s:ℝ))

theorem at_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] : fourier ν 0 = 1 := by
  simp [PeakFlat.ActualFourierLaw.fourier, charFun_zero, measureReal_def]

theorem reflection (ν : Measure ℝ) (x : ℝ) :
    fourier ν (-x) = (starRingEnd ℂ) (fourier ν x) := by
  unfold PeakFlat.ActualFourierLaw.fourier
  rw [smul_neg,charFun_neg]

theorem modulus_abs (ν : Measure ℝ) (x : ℝ) :
    ‖fourier ν |x|‖=‖fourier ν x‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,reflection,Complex.norm_conj]

namespace Law
variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} (H : Law s p ν)
include H

theorem base_real : (3:ℝ)≤s := by exact_mod_cast H.base
theorem large : (1:ℝ)<s := lt_of_lt_of_le (by norm_num) H.base_real
theorem pos : (0:ℝ)<s := lt_trans zero_lt_one H.large

variable [IsProbabilityMeasure ν]

theorem step (x : ℝ) :
    fourier ν ((s:ℝ)*x) = mask p x * fourier ν x := by
  let w : Fin 2 → ℝ := ![1-p,p]
  let A : Fin 2 → ℝ →L[ℝ] ℝ := fun _ => (s:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let b : Fin 2 → ℝ := ![0,(s:ℝ)⁻¹]
  have hw : ∀ i ∈ Finset.univ, 0≤w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr H.less.le
    · exact H.positive.le
  have hν : ν=∑ i,ENNReal.ofReal (w i) • ν.map (fun y => A i y + b i) := by
    rw [Fin.sum_univ_two]
    simp only [A,w,b,Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,add_zero]
    convert H.selfSimilar using 1
    congr 3
    all_goals funext y; ring
  have ha (i : Fin 2) : (A i).adjoint ((s:ℝ)*x) = x := by
    simp [A,H.pos.ne']
  have h0 : PeakFlat.LowPassSchwartz.phase ((s:ℝ)*x) 0 = 1 := by
    simp [PeakFlat.LowPassSchwartz.phase]
  have h1 : PeakFlat.LowPassSchwartz.phase ((s:ℝ)*x) (s:ℝ)⁻¹ =
      PeakFlat.PhaseIntegerDistance.phase x := by
    have hinner : inner ℝ (s:ℝ)⁻¹ ((s:ℝ)*x) = x := by
      change (s:ℝ)*x*(s:ℝ)⁻¹ = x
      field_simp [H.pos.ne']
    rw [PeakFlat.LowPassSchwartz.phase,phase_exponential,hinner]
  rw [fourier_similarity_equation Finset.univ w A b ν hw hν,Fin.sum_univ_two]
  simp only [w,b,Matrix.cons_val_zero,Matrix.cons_val_one,h0,h1,ha,mask,Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

theorem down (x : ℝ) :
    fourier ν x = mask p (x/(s:ℝ)) * fourier ν (x/(s:ℝ)) := by
  simpa only [mul_div_cancel₀ x H.pos.ne'] using H.step (x/(s:ℝ))

theorem monotone_step (x : ℝ) : ‖fourier ν ((s:ℝ)*x)‖ ≤ ‖fourier ν x‖ := by
  rw [H.step, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_le_one H.positive H.less x)

theorem antitone_orbit (x : ℝ) :
    Antitone (fun n : ℕ => ‖fourier ν ((s:ℝ)^n*x)‖) := by
  apply antitone_nat_of_succ_le
  intro n
  simpa only [pow_succ',mul_assoc] using H.monotone_step ((s:ℝ)^n*x)

theorem integer_orbit (k : ℤ) (n : ℕ) :
    fourier ν ((s:ℝ)^n * (k:ℝ)) = fourier ν (k:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : mask p ((s:ℝ)^n*(k:ℝ)) = 1 := by
      exact_mod_cast mask_int p ((s:ℤ)^n*k)
    rw [pow_succ',mul_assoc,H.step,hk,one_mul,ih]

theorem at_powers (n : ℕ) : fourier ν ((s:ℝ)^n) = fourier ν 1 := by
  simpa using H.integer_orbit 1 n

omit [IsProbabilityMeasure ν] in
theorem scaled_zero (x : ℝ) :
    Tendsto (fun n : ℕ => x/(s:ℝ)^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt H.large)

theorem scaled_one (x : ℝ) :
    Tendsto (fun n : ℕ => ‖fourier ν (x/(s:ℝ)^n)‖) atTop (𝓝 1) := by
  simpa only [at_zero,norm_one] using
    ((fourier_continuous ν).continuousAt.tendsto.comp (H.scaled_zero x)).norm

end Law
end PeakDigits
