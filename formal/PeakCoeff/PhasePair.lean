import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Fourier cancellation for two consecutive times of the tripling map.
Every coefficient, including the constant coefficient, is strictly
smaller in norm than the untwisted one. -/

noncomputable section
namespace PeakCoeff
open Finset

def phasePair (j b : ℤ) (ω : ℝ) : ℂ :=
  Complex.exp (((j:ℝ)-2*(b:ℝ))*ω*Complex.I)

theorem phasePair_unit (j b : ℤ) (ω : ℝ) : ‖phasePair j b ω‖ = 1 := by
  unfold phasePair
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (((j:ℝ)-2*(b:ℝ))*ω)

theorem phasePair_distinct (j : ℤ) {ω : ℝ} (h : ∀ n : ℤ, ω ≠ n * Real.pi) :
    phasePair j 0 ω ≠ phasePair j 1 ω := by
  intro he
  unfold phasePair at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp
    (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he)
  have hx := congrArg Complex.im hn
  apply h n
  norm_num [Complex.mul_im,Complex.mul_re] at hx
  linarith

def twoStepTerm (c : ℤ → ℝ) (ω : ℝ) (j b : ℤ) : ℂ :=
  (c (j-3*b) * c b) • phasePair j b ω

theorem two_step_strict (c : ℤ → ℝ) (hc : ∀ j, 0 < c j) (hs : Summable c)
    {ω : ℝ} (h : ∀ n : ℤ, ω ≠ n * Real.pi) (j : ℤ) :
    ‖∑' b, twoStepTerm c ω j b‖ < ∑' b, c (j-3*b) * c b := by
  let f := twoStepTerm c ω j
  let w := fun b : ℤ => c (j-3*b) * c b
  have hw (b : ℤ) : 0 < w b := mul_pos (hc _) (hc b)
  have hn (b : ℤ) : ‖f b‖ = w b := by
    change ‖w b • phasePair j b ω‖ = _
    rw [Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw b),phasePair_unit,mul_one]
  have hf : Summable (fun b => ‖f b‖) := by
    simp only [hn]
    apply Summable.of_nonneg_of_le (fun b => (hw b).le) _ (hs.mul_left (∑' i, c i))
    intro b
    exact mul_le_mul_of_nonneg_right (hs.le_tsum (j-3*b) (fun i _ => (hc i).le))
      (hc b).le
  have hneq : ¬SameRay ℝ (f 0) (f 1) := by
    have hnz (b : ℤ) : f b ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hw b)
    intro he
    have H := he.inv_norm_smul_eq (hnz 0) (hnz 1)
    rw [hn,hn] at H
    change (w 0)⁻¹ • (w 0 • phasePair j 0 ω) =
      (w 1)⁻¹ • (w 1 • phasePair j 1 ω) at H
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hw 0).ne',
      inv_mul_cancel₀ (hw 1).ne', Complex.ofReal_one,one_mul] at H
    exact phasePair_distinct j h H
  have hpair := norm_add_lt_of_not_sameRay hneq
  have hsum : ‖∑' b, f b‖ < ∑' b, ‖f b‖ := by
    let s : Finset ℤ := {0,1}
    rw [← hf.of_norm.sum_add_tsum_compl (s:=s),
        ← hf.sum_add_tsum_compl (s:=s)]
    apply lt_of_le_of_lt (norm_add_le _ _)
    apply add_lt_add_of_lt_of_le _ (norm_tsum_le_tsum_norm (hf.subtype _))
    simpa only [s, sum_insert (show (0:ℤ) ∉ ({1}:Finset ℤ) by simp),sum_singleton]
      using hpair
  simpa only [hn] using hsum

end PeakCoeff
