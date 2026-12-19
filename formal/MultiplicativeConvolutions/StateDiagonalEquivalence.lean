import MultiplicativeConvolutions.ActualBoundedFinalStates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A permissible signed physical state is an actual continuous
linear equivalence. Both of the operator norms used by the annular
Fourier estimate are controlled before any cylinders are selected. -/
noncomputable section
namespace MultiplicativeConvolutions.StateDiagonalEquivalence
open MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.ActualRenewalState
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem column_ne_zero {W : ℝ} {c : State I} (hc : valid W c) (i : I) : (c i).2≠0 :=
  abs_pos.mp ((Real.exp_pos _).trans_le (hc i).1)

def diag {W : ℝ} (c : State I) (hc : valid W c) : (I→ℝ)≃L[ℝ](I→ℝ) :=
  ContinuousLinearEquiv.piCongrRight (fun i=>(LinearEquiv.smulOfNeZero ℝ ℝ (c i).2 (column_ne_zero hc i)).toContinuousLinearEquiv)

omit [Fintype I] in
theorem diag_apply {W : ℝ} (c : State I) (hc : valid W c) (x : I→ℝ) (i : I) :
    diag c hc x i=(c i).2*x i := rfl

omit [Fintype I] in
theorem diag_inverse_apply {W : ℝ} (c : State I) (hc : valid W c) (x : I→ℝ) (i : I) :
    (diag c hc).symm x i=(c i).2⁻¹*x i := rfl

theorem diagonal_bounds {W : ℝ} (c : State I) (hc : valid W c) :
    ‖(diag c hc).toContinuousLinearMap‖≤1 ∧ ‖(diag c hc).symm.toContinuousLinearMap‖≤Real.exp W := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x;rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change |(c i).2*x i|≤_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hc i).2 (abs_nonneg _)).trans ((one_mul _).le.trans (norm_le_pi_norm x i))
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr
    intro i
    change |(c i).2⁻¹*x i|≤_
    rw [abs_mul,abs_inv]
    have hInv : |(c i).2|⁻¹≤Real.exp W := by
      have h := inv_anti₀ (Real.exp_pos _) (hc i).1
      rwa [Real.exp_neg,inv_inv] at h
    exact mul_le_mul hInv (norm_le_pi_norm x i) (abs_nonneg _) (Real.exp_pos _).le
end MultiplicativeConvolutions.StateDiagonalEquivalence
