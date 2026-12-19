import PeakCoeff.Digits.Angles
import PeakCoeff.Digits.DigitPeaks

/-! The phase at the first peak for equal weights is exact. The proof
bounds the discrepancy using only continuity at zero, without requiring
a choice of logarithm for an infinite product. -/

noncomputable section
namespace PeakDigits
open Real MeasureTheory PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate Filter Topology

def angle (s : ℕ) := π/((s:ℝ)-1)

def mismatch (s : ℕ) (ν : Measure ℝ) (x : ℝ) :=
  ‖fourier ν x - (‖fourier ν x‖:ℂ)*cis (angle s*x)‖

theorem mismatch_continuous (s : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (mismatch s ν) :=
  ((fourier_continuous ν).sub ((Complex.continuous_ofReal.comp (fourier_continuous ν).norm).mul
    (cis_continuous.comp (continuous_const.mul continuous_id)))).norm

theorem mismatch_zero (s : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    mismatch s ν 0 = 0 := by simp [mismatch,at_zero,cis_zero]

def paperPhase (ν : Measure ℝ) (x : ℝ) : ℂ :=
  (starRingEnd ℂ) (fourier ν x) / (peakHeight ν : ℂ)

theorem paperPhase_neg (ν : Measure ℝ) (x : ℝ) :
    paperPhase ν (-x) = (starRingEnd ℂ) (paperPhase ν x) := by
  rw [paperPhase,paperPhase,reflection,map_div₀,Complex.conj_ofReal]

namespace Law
variable {s : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s (1/2) ν)
include H

theorem mismatch_le {x : ℝ} (hx : |x|<1/2) : mismatch s ν (s*x) ≤ mismatch s ν x := by
  have hc : 0<cos (π*x) := by
    apply cos_pos_of_mem_Ioo
    rw [Set.mem_Ioo, ←abs_lt,abs_mul,abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have he : angle s * (s*x) = π*x + angle s*x := by
    unfold angle
    field_simp [sub_ne_zero.mpr H.large.ne']
    ring
  have hh : ‖mask (1/2) x‖ = cos (π*x) := by
    rw [mask_half,norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  unfold mismatch
  rw [H.step,norm_mul,hh,Complex.ofReal_mul,mask_half,he,cis_add]
  rw [show (cos (π*x):ℂ)*cis (π*x)*fourier ν x -
      ((cos (π*x):ℂ)*(‖fourier ν x‖:ℂ))*(cis (π*x)*cis (angle s*x)) =
      (cos (π*x):ℂ)*cis (π*x)*(fourier ν x - (‖fourier ν x‖:ℂ)*cis (angle s*x)) by ring,
      ←mask_half,norm_mul,hh]
  exact mul_le_of_le_one_left (norm_nonneg _) (cos_le_one _)

theorem half_phase : fourier ν 1 = (peakHeight ν:ℂ)*cis (angle s) := by
  let f := fun n : ℕ => mismatch s ν (1/(s:ℝ)^n)
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    have hl := H.mismatch_le (H.inverse_small n)
    rw [pow_succ',←div_div,mul_div_assoc',mul_div_cancel₀ _ H.pos.ne'] at hl
    simpa only [f,pow_succ',←div_div] using hl
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa only [mismatch_zero] using
      ((mismatch_continuous s ν).continuousAt.tendsto.comp (H.scaled_zero 1))
  have he : mismatch s ν 1 ≤ 0 := by simpa [f] using hm.ge_of_tendsto hlim 0
  unfold mismatch at he
  rw [H.height]
  simpa only [mul_one] using sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem half_paperPhase (n : ℕ) :
    paperPhase ν ((s:ℝ)^n) = cis (-angle s) := by
  have hne : (peakHeight ν : ℂ)≠0 := by
    rw [Complex.ofReal_ne_zero,H.height]
    exact H.height_pos.ne'
  rw [paperPhase,H.at_powers,H.half_phase,map_mul,Complex.conj_ofReal,cis_neg,
    mul_div_cancel_left₀ _ hne]

end Law
end PeakDigits
