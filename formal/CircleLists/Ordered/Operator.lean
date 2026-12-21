import CircleLists.Ordered.Forms

/-! Norm consequence in the genuine Euclidean operator norm on rectangular complex matrices. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped Matrix.Norms.L2Operator

variable {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z] [DecidableEq W]

theorem norm_gram (T : Matrix Z W ℂ) : ‖gram T‖ = ‖T‖^2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
  rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h
  exact h.trans (pow_two _).symm


theorem norm_square_le {T : Matrix Z W ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : gram T ≤ c • (1 : Matrix Z Z ℂ)) :
    ‖T‖^2 ≤ c := by
  apply (Real.le_sqrt (norm_nonneg T) hc).mp
  rw [←Matrix.l2_opNorm_conjTranspose T,Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c)
  intro x
  have hh := adjoint_le h x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hc]
  exact hh

variable {I : Type*} [Fintype I] {F : I → Matrix Z Z ℂ}
variable {S : I → Finset Z} {M r L : ℝ}

theorem small_operator {T : Matrix Z W ℂ} (h : ∀ i, (F i).IsHermitian)
    (hs : ∀ i, Supported (S i) (F i)) (hk : ∀ z, (hits S z:ℝ) ≤ L)
    (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M)
    (hT : gram T ≤ M • (1 : Matrix Z Z ℂ) + ∑ i, F i) :
    ‖damp r F * T‖^2 ≤ M+r*(Real.sqrt L/2) := by
  have hh : ∀ z, (hits S z:ℝ) ≤ (Real.sqrt L)^2 := by
    rw [Real.sq_sqrt hL.le]
    exact hk
  exact norm_square_le (by positivity) (small_damp_one h hs hh (by positivity) hr hM hT)

end CircleLists.Ordered
