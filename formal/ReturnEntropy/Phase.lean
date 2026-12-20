import ReturnEntropy.Chord
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.AddCircle

/-! Fourier variance control for arbitrary invariant circle probabilities. -/
noncomputable section
namespace ReturnEntropy
open MeasureTheory

variable (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]

def coefficient (k : ℕ) : ℂ := ∫ x, phase (k • x) ∂μ

theorem variance_formula (k : ℕ) (z : ℂ) :
    ∫ x, ‖phase (k • x) - z‖ ^ 2 ∂μ =
      1 + ‖z‖ ^ 2 - 2 * (coefficient μ k * (starRingEnd ℂ) z).re := by
  have hi : Integrable (fun x : UnitAddCircle => phase (k • x)) μ :=
    (phase_continuous.comp (continuous_id.nsmul k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj := hi.mul_const ((starRingEnd ℂ) z)
  have he : ∀ x : UnitAddCircle, ‖phase (k • x) - z‖ ^ 2 =
      (1 + ‖z‖ ^ 2) - 2 * RCLike.re (phase (k • x) * (starRingEnd ℂ) z) := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
      ← Complex.sq_norm, phase_norm, one_pow]
    rfl
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hj.re.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_re hj, integral_mul_const]
  rfl

theorem variance_centered (k : ℕ) :
    ∫ x, ‖phase (k • x) - coefficient μ k‖ ^ 2 ∂μ = 1 - ‖coefficient μ k‖ ^ 2 := by
  rw [variance_formula, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  ring

omit [IsProbabilityMeasure μ] in
theorem invariant_coefficient {p : ℕ}
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ)
    (k : ℕ) : coefficient μ (p*k) = coefficient μ k := by
  have h : Continuous (fun x : UnitAddCircle => phase (k • x)) :=
    phase_continuous.comp (continuous_id.nsmul k)
  have he := integral_map_of_stronglyMeasurable (μ := μ) hp.measurable h.stronglyMeasurable
  rw [hp.map_eq] at he
  unfold coefficient
  simp_rw [mul_comm p k, mul_smul]
  exact he.symm

theorem phase_concentration {p : ℕ} (pos : 1 ≤ p)
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ)
    (k : ℕ) :
    16 * (∫ x, ‖((p-1)*k) • x‖ ^ 2 ∂μ) ≤ 4 * (1 - ‖coefficient μ k‖ ^ 2) := by
  let z := coefficient μ k
  have hi (l : ℕ) : Integrable (fun x : UnitAddCircle => ‖phase (l • x) - z‖ ^ 2) μ :=
    (((phase_continuous.comp (continuous_id.nsmul l)).sub continuous_const).norm.pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun x : UnitAddCircle => ‖((p-1)*k) • x‖ ^ 2) μ :=
    ((continuous_id.nsmul _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hb.const_mul 16)
    (((hi (p*k)).const_mul 2).add ((hi k).const_mul 2)) (by
      intro x
      have eq : ((p-1)*k) • x = (p*k) • x - k • x := by
        apply eq_sub_iff_add_eq.mpr
        rw [← add_smul, Nat.sub_one_mul, Nat.sub_add_cancel
          (show k ≤ p * k by simpa using Nat.mul_le_mul_right k pos)]
      change 16 * ‖((p-1)*k) • x‖ ^ 2 ≤ _
      rw [eq]
      exact centered_chord ((p*k) • x) (k • x) z)
  have v : (∫ x, ‖phase ((p*k) • x) - z‖ ^ 2 ∂μ) = 1 - ‖z‖ ^ 2 := by
    simpa only [invariant_coefficient μ hp k] using variance_centered μ (p*k)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ((hi (p*k)).const_mul 2)
    ((hi k).const_mul 2), integral_const_mul, integral_const_mul, v,
    variance_centered] at h
  unfold z at h
  linarith

end ReturnEntropy
