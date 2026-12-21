import LabelledTrees.Flow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Uniform finite-horizon bounds up to the pole

No asymptotic expansion of an iterated near-critical recursion is
needed. The derivative of the concrete iterated binomial polynomial
is bracketed by the derivatives of two rational functions.
-/

namespace LabelledTrees

noncomputable section

/-- Auxiliary form of the comparison with any upper bound L on the
majorant after n steps. -/
theorem compare_iterates {M n : ℕ} (hM : 2 ≤ M) {u L : ℝ} (hu : 0 ≤ u)
    (hn : n * varianceHalf M * u < 1) (hL : flow (n * varianceHalf M) u ≤ L) :
    let a := varianceHalf M
    let b := lowerRate a L
    let g := binomialStep M
    flow (n * b) u ≤ g^[n] u ∧ g^[n] u ≤ flow (n * a) u ∧
    ∃ d : ℝ, HasDerivAt (g^[n]) d u ∧ slope (n * b) u ≤ d ∧ d ≤ slope (n * a) u := by
  let a := varianceHalf M
  let b := lowerRate a L
  let g := binomialStep M
  have ha : 0 < a := varianceHalf_pos hM
  have hl : 0 ≤ L := (div_nonneg hu (sub_nonneg.mpr hn.le)).trans hL
  obtain ⟨hb, hba⟩ := lowerRate_bounds ha hl
  change flow (n * b) u ≤ g^[n] u ∧ g^[n] u ≤ flow (n * a) u ∧
    ∃ d : ℝ, HasDerivAt (g^[n]) d u ∧ slope (n * b) u ≤ d ∧ d ≤ slope (n * a) u
  induction n with
  | zero =>
    refine ⟨?_, ?_, 1, ?_, ?_, ?_⟩
    · simp [flow]
    · simp [flow]
    · simpa only [Function.iterate_zero] using hasDerivAt_id u
    · simp [slope]
    · simp [slope]
  | succ n ih =>
    rw [Nat.cast_succ] at hn hL ⊢
    have hn' : n * a * u < 1 := by
      change (n + 1 : ℝ) * a * u < 1 at hn
      nlinarith [mul_nonneg ha.le hu]
    have hupp : flow (n * a) u ≤ L := by
      have ht : (n : ℝ) * a ≤ (n + 1 : ℝ) * a := by linarith
      exact (flow_mono (by positivity) ht hu le_rfl hn).1.trans hL
    obtain ⟨hlo, hhi, d, hd, hdl, hdu⟩ := ih hn' hupp
    have hNb : (n + 1 : ℝ) * b * u < 1 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ (n + 1 : ℝ))) hu).trans_lt hn
    obtain ⟨_, hfl, hsl⟩ := flow_formula (n := n) (a := b) hb.le hu hNb
    obtain ⟨hnext, hfu, hsu⟩ := flow_formula (n := n) (a := a) ha.le hu hn
    have hden : n * b * u < 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg n)) hu).trans_lt hn'
    have hlow : 0 ≤ flow (n * b) u := div_nonneg hu (sub_nonneg.mpr hden.le)
    have hx : 0 ≤ g^[n] u := hlow.trans hlo
    have hax : a * g^[n] u < 1 := (mul_le_mul_of_nonneg_left hhi ha.le).trans_lt hnext
    have hbx : b * g^[n] u < 1 := (mul_le_mul_of_nonneg_right hba hx).trans_lt hax
    obtain ⟨hFlowB, hSlopeB⟩ := flow_mono hb.le le_rfl hlow hlo hbx
    obtain ⟨hFlowA, hSlopeA⟩ := flow_mono ha.le le_rfl hx hhi hnext
    have hxl := hhi.trans hupp
    have h0 : 0 ≤ slope (n * b) u := by unfold slope; positivity
    have hd0 : 0 ≤ d := h0.trans hdl
    rw [Function.iterate_succ_apply', ← hfl, ← hfu]
    refine ⟨hFlowB.trans (step_lower hM hx hax hxl),
      (step_upper hM hx hax).trans hFlowA, binomialSlope M (g^[n] u) * d, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ']
      exact (binomial_deriv hM (g^[n] u)).comp u hd
    · rw [← hsl]
      exact mul_le_mul (hSlopeB.trans (slope_lower hM hx hxl)) hdl h0
        (by unfold binomialSlope; positivity)
    · rw [← hsu]
      exact mul_le_mul ((slope_upper hM hx hax).trans hSlopeA) hdu hd0
        (by unfold slope; positivity)

/-- The generating function E[(1+u)^Z] of the size-biased count, in
derivative form. The probabilistic identification is separate. -/
def spinePolynomial (M n : ℕ) (u : ℝ) : ℝ :=
  (1 + u) * deriv ((binomialStep M)^[n]) u

theorem spine_bounds {M n : ℕ} (hM : 2 ≤ M) {u : ℝ} (hu : 0 ≤ u)
    (hn : n * varianceHalf M * u < 1) :
    let a := varianceHalf M
    let b := a / (1 + 2 * a * (u / (1 - n * a * u)))
    (1 + u) / (1 - n * b * u)^2 ≤ spinePolynomial M n u ∧
    spinePolynomial M n u ≤ (1 + u) / (1 - n * a * u)^2 := by
  obtain ⟨_, _, d, hd, hdl, hdu⟩ := compare_iterates hM hu hn le_rfl
  unfold spinePolynomial
  rw [hd.deriv]
  have hp : 0 ≤ 1 + u := by positivity
  constructor
  · simpa only [slope, lowerRate, flow, ← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hdl hp
  · simpa only [slope, ← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hdu hp

end

end LabelledTrees
