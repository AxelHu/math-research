module
public import PriceMixed.Cross
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Logarithmic rank estimates in intrinsic and matrix coordinates
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix Module
open scoped BigOperators

variable {K X Y Z I J : Type*} [Field K] [Fintype K]

/-- Numerical conversion of the squared correlation estimate. -/
theorem rank_cost {p v l : ℝ} (hp : 0 < p) {r a : ℕ}
    (h : Real.exp (-(2 ^ a * l)) ≤ v) (hv : v ^ 2 * p ^ r ≤ 1) :
    (r : ℝ) * Real.log p ≤ 2 * 2 ^ a * l := by
  have he : Real.exp (-2 * (2 ^ a * l) + (r : ℝ) * Real.log p) ≤ 1 := by
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hp]
    rw [show -2 * (2 ^ a * l) = ((2 : ℕ) : ℝ) * (-(2 ^ a * l)) by push_cast; ring,
      Real.exp_natCast_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h 2)
      (pow_nonneg hp.le r)).trans hv
  linarith [Real.exp_le_one_iff.mp he]

section Intrinsic

variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module K X] [Module K Y] [Module K Z] [Fintype X] [Fintype Y]

/-- No choice of basis or equality of the two block dimensions is required. -/
theorem cross_charge {χ : K → ℂ} (hχ : Character χ)
    {E : Z →ₗ[K] (Y →ₗ[K] K)} (he : Function.Injective E)
    (B : X →ₗ[K] Z)
    {f : X → ℂ} {g : Y → ℂ} (hf : Disk f) (hg : Disk g) {a : ℕ} {l : ℝ}
    (h : Real.exp (-(2 ^ a * l)) ≤
      ‖𝔼 z : X × Y, g z.2 * (f z.1 * χ (E (B z.1) z.2))‖) :
    (finrank K B.range : ℝ) * Real.log (Fintype.card K) ≤ 2 * 2 ^ a * l :=
  rank_cost (by positivity) h (cross_rank hχ he B hf hg)

end Intrinsic

section Matrix

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype K] [DecidableEq J] in
theorem dot_injective :
    Function.Injective (dotProductBilin (m := J) (A := K) K K) := by
  classical
  intro x y h
  ext j
  have he : x ⬝ᵥ Pi.single j 1 = y ⬝ᵥ Pi.single j 1 := by
    exact DFunLike.congr_fun h (Pi.single j 1)
  simpa only [dotProduct_single_one] using he

/-- A cross block in ordinary matrix notation. -/
theorem matrix_bound {χ : K → ℂ} (hχ : Character χ)
    (B : Matrix J I K) {f : (I → K) → ℂ} {g : (J → K) → ℂ}
    (hf : Disk f) (hg : Disk g) :
    ‖𝔼 z : (I → K) × (J → K), g z.2 * (f z.1 * χ ((B *ᵥ z.1) ⬝ᵥ z.2))‖ ^ 2 *
      (Fintype.card K : ℝ) ^ B.rank ≤ 1 :=
  by
    rw [← Matrix.finrank_range_mulVecLin]
    exact cross_rank hχ dot_injective B.mulVecLin hf hg

/-- The rank bound used for the quadratic cross block in lists.tex. -/
theorem matrix_charge {χ : K → ℂ} (hχ : Character χ)
    (B : Matrix J I K) {f : (I → K) → ℂ} {g : (J → K) → ℂ}
    (hf : Disk f) (hg : Disk g) {a : ℕ} {l : ℝ}
    (h : Real.exp (-(2 ^ a * l)) ≤
      ‖𝔼 z : (I → K) × (J → K), g z.2 * (f z.1 * χ ((B *ᵥ z.1) ⬝ᵥ z.2))‖) :
    (B.rank : ℝ) * Real.log (Fintype.card K) ≤ 2 * 2 ^ a * l :=
  rank_cost (by positivity) h (matrix_bound hχ B hf hg)

end Matrix
end
end PhasePrices.Mixed
