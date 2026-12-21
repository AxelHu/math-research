import SemigroupLimits.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The analytic part of a squared magnitude

The proof uses only the constant term of the square of a polynomial with
nonnegative spectrum. It avoids any choice of a Fourier summation method.
-/

namespace SemigroupLimits

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

def energy (f : Wave) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂haar
def fourth (f : Wave) : ℝ := ∫ x, ‖f x‖ ^ 4 ∂haar

theorem energy_nonneg (f : Wave) : 0 ≤ energy f :=
  integral_nonneg fun x => sq_nonneg ‖f x‖

theorem Modes.liftReal {S : Set ℤ} {f : Wave} (hf : Modes S f) :
    ∃ H, Modes (Ici 0) H ∧ (avg H).im = 0 ∧ ∀ x, (H x).re = (f x).re := by
  induction hf with
  | zero => exact ⟨0, .zero, by simp, fun _ => rfl⟩
  | @mode n _ a =>
    obtain h | h | h := lt_trichotomy 0 n
    · have hg : Modes (Ioi 0) (a • (fourier n : Wave)) := .mode (mem_Ioi.mpr h) a
      exact ⟨_, .mode (mem_Ici.mpr h.le) a, by rw [hg.avg_eq_zero (by simp)]; rfl, fun _ => rfl⟩
    · subst n
      refine ⟨(a.re : ℂ) • (1 : Wave), (Modes.one (mem_Ici.mpr le_rfl)).smul _, ?_, ?_⟩
      · simp
      · intro x
        rw [char_zero]
        change ((a.re : ℂ) * 1).re = (a * 1).re
        simp
    · have hg : Modes (Iio 0) (a • (fourier n : Wave)) := .mode (mem_Iio.mpr h) a
      refine ⟨star (a • (fourier n : Wave)), hg.conjugate ?_, ?_, fun x => ?_⟩
      · exact fun _ hi => mem_Ici.mpr (neg_nonneg.mpr (mem_Iio.mp hi).le)
      · rw [avg_star, hg.avg_eq_zero (by simp)]
        simp
      · exact Complex.conj_re _
  | add _ _ ih₁ ih₂ =>
    obtain ⟨H, hH, hμ, hx⟩ := ih₁
    obtain ⟨G, hG, hν, hy⟩ := ih₂
    refine ⟨H+G, .add hH hG, by simp [hμ, hν], ?_⟩
    intro x
    simp [hx, hy]

theorem analytic_energy {H W : Wave} (hH : Modes (Ici 0) H)
    (hμ : (avg H).im = 0) (hx : ∀ x, (H x).re = ‖W x‖^2) :
    energy H ≤ 2 * fourth W := by
  have hpos : 0 ≤ (avg (H*H)).re := by
    rw [hH.mean_mul hH, Complex.mul_re, hμ, zero_mul, sub_zero]
    exact mul_self_nonneg _
  have hid : energy H + (avg (H*H)).re = 2 * fourth W := by
    rw [energy, avg_re, fourth,
      ← integral_add (real_integrable (H.continuous.norm.pow 2))
        (real_integrable (f := fun x => ((H*H) x).re)
          (Complex.continuous_re.comp (H*H).continuous)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [ContinuousMap.mul_apply, Complex.mul_re, Complex.sq_norm,
      Complex.normSq_apply, hx]
    ring
  linarith

theorem Modes.analyticSquare {S : Set ℤ} {W : Wave} (hw : Modes S W) :
    ∃ H, Modes (Ici 0) H ∧ (∀ x, (H x).re = ‖W x‖^2) ∧ energy H ≤ 2 * fourth W := by
  have hs : Modes univ (star W) := hw.conjugate fun _ _ => mem_univ _
  have hp : Modes univ (W * star W) := hw.mul hs fun _ _ _ _ => mem_univ _
  obtain ⟨H, hH, hμ, hx⟩ := hp.liftReal
  have hRe : ∀ x, (H x).re = ‖W x‖^2 := by
    intro x
    rw [hx]
    change (W x * conj (W x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact ⟨H, hH, hRe, analytic_energy hH hμ hRe⟩

end
end SemigroupLimits
