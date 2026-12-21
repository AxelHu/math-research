import CircleLists.Ordered.SmallKernel

/-! The regularized square sum is bounded by one quarter of identity. No diagonalization is used. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem centered (W : Matrix Z Z ℂ) :
    (W-(1/2:ℝ) • (1 : Matrix Z Z ℂ)) * (W-(1/2:ℝ) • (1 : Matrix Z Z ℂ)) =
    (1/4:ℝ) • (1 : Matrix Z Z ℂ) - (W-W*W) := by
  have hl : W * ((1/2:ℝ) • (1 : Matrix Z Z ℂ)) = (1/2:ℝ) • (W*1) :=
    Matrix.mul_smul _ _ _
  have hr : ((1/2:ℝ) • (1 : Matrix Z Z ℂ)) * W = (1/2:ℝ) • (1*W) :=
    Matrix.smul_mul _ _ _
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hl,hr,square_smul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,show (1/2:ℝ)^2=1/4 by norm_num]
  have hh : (1/2:ℝ) • W + (1/2:ℝ) • W = W := by
    erw [←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  rw [show W * W - (1/2:ℝ) • W - ((1/2:ℝ) • W - (1/4:ℝ) • (1 : Matrix Z Z ℂ)) =
      (1/4:ℝ) • 1 - (((1/2:ℝ) • W + (1/2:ℝ) • W) - W*W) by abel,hh]

theorem quarter {B : Matrix Z Z ℂ} (h : B.PosSemidef) :
    resolvent B * B * resolvent B ≤ (1/4:ℝ) • (1 : Matrix Z Z ℂ) := by
  have hh := squared_psd ((Resolvent.inverse_pos h).isHermitian.sub
    (hermitian_scale isHermitian_one (1/2:ℝ)))
  rw [centered] at hh
  rw [Matrix.le_iff,Resolvent.energy h]
  exact hh

end CircleLists.Ordered
