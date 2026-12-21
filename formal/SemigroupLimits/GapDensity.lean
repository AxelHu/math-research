import SemigroupLimits.AnalyticWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive analytic densities with an exact two-sided Fourier gap

We use a complex-valued continuous map to keep multiplication pointwise.
The field 'bounds' identifies its values with real numbers in [1/2,3/2].
-/

namespace SemigroupLimits

noncomputable section
open Set
open scoped ComplexConjugate

structure GapDensity (B : ℤ) (f : Wave) : Prop where
  analytic : AnalyticWave f
  bounds : ∀ x, ∃ y : ℝ, 1/2 ≤ y ∧ y ≤ 3/2 ∧ f x = y
  normalized : avg f = 1
  gap : ∀ n : ℤ, n ≠ 0 → |n| ≤ B → fourierCoeff f n = 0

theorem GapDensity.real {B : ℤ} {f : Wave} (hf : GapDensity B f) :
    star f = f := by
  ext x
  obtain ⟨y, _, _, hy⟩ := hf.bounds x
  rw [ContinuousMap.star_apply, hy, Complex.star_def, Complex.conj_ofReal]

theorem GapDensity.constant (B : ℤ) : GapDensity B 1 := by
  refine ⟨.one, fun _ => ⟨1, by norm_num, by norm_num, by simp⟩, avg_one, ?_⟩
  intro n hn _
  rw [coeff_eq, mul_one, avg_fourier, if_neg (neg_ne_zero.mpr hn)]

theorem Above.smul {B : ℤ} {F : Wave} (hF : Above B F) (a : ℂ) :
    Above B (a • F) := by
  intro Q hQ
  rw [star_smul, mul_smul_comm, avg_smul, hF Q hQ, mul_zero]

def perturb (G : Wave) (c : ℝ) : Wave := 1 + (c : ℂ) • (G + star G)

theorem perturb_value (G : Wave) (c : ℝ) (x : Point) :
    perturb G c x = ((1 + c * (2 * (G x).re) : ℝ) : ℂ) := by
  change 1 + (c : ℂ) * (G x + conj (G x)) = _
  rw [Complex.add_conj]
  push_cast
  rfl

theorem Above.perturb {B : ℤ} {G : Wave} (hB : 0 ≤ B) (hG : Above B G)
    (hA : AnalyticWave G) {R : ℝ} (h : ∀ x, ‖G x‖ ≤ R)
    {c : ℝ} (hc : 4 * |c| * R ≤ 1) : GapDensity B (perturb G c) := by
  refine ⟨.add .one ((hA.add hA.conjugate).smul _), ?_, ?_, ?_⟩
  · intro x
    have hi := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h x))
      (abs_nonneg c)
    have habs : |c * (2 * (G x).re)| ≤ 1/2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    obtain ⟨h₁, h₂⟩ := abs_le.mp habs
    exact ⟨_, by linarith, by linarith, perturb_value G c x⟩
  · simp [SemigroupLimits.perturb, hG.mean_zero hB]
  · intro n hn hnb
    have h₁ := hG.coeff_zero ((le_abs_self n).trans hnb)
    have h₂ := hG (fourier (-n)) (.single (mem_Iic.mpr ((neg_le_abs n).trans hnb)))
    rw [coeff_eq] at h₁
    rw [coeff_eq, SemigroupLimits.perturb, mul_add, mul_one, mul_smul_comm, mul_add,
      avg_add, avg_fourier, if_neg (neg_ne_zero.mpr hn), avg_smul, avg_add, h₁, h₂]
    simp

end
end SemigroupLimits
