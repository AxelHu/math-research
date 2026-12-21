import CircleLists.Ordered.IntegratedYoung

/-! An actual L² input inequality proved from the compressed Gram matrix by duality. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [Fintype Z] [MeasurableSpace W] {ν : Measure W}
variable {u : W → Z → ℂ} {b : W → ℂ}

variable {K A : Matrix Z Z ℂ} {c : ℝ} [DecidableEq Z]

theorem compressed_form (h : K * A * Kᴴ ≤ c • (1 : Matrix Z Z ℂ))
    (x : EuclideanSpace ℂ Z) :
    (star (Kᴴ *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ (Kᴴ *ᵥ x.ofLp))).re ≤ c * ‖x‖^2 := by
  have h' := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec,dotProduct_sub] at h'
  erw [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,vector_norm,
    Complex.real_smul,←Complex.ofReal_mul,←mulVec_mulVec,←mulVec_mulVec] at h'
  have he := (Complex.nonneg_iff.mp h').1
  rw [Complex.sub_re,Complex.ofReal_re,sub_nonneg,dotProduct_mulVec] at he
  rw [star_mulVec,conjTranspose_conjTranspose]
  exact he

omit [DecidableEq Z] in
theorem forward_form (K : Matrix Z Z ℂ) (v : Z → ℂ) :
    (star (Kᴴ *ᵥ (K *ᵥ v)) ⬝ᵥ v).re =
      ‖(EuclideanSpace.equiv Z ℂ).symm (K *ᵥ v)‖^2 := by
  have h := vector_norm ((EuclideanSpace.equiv Z ℂ).symm (K *ᵥ v))
  change star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = _ at h
  rw [star_mulVec Kᴴ,conjTranspose_conjTranspose,←dotProduct_mulVec,h,Complex.ofReal_re]

theorem forward_bound (hu : ∀ z, MemLp (fun w => u w z) 2 ν) (hb : MemLp b 2 ν)
    (hc : 0 < c) (h : K * avg ν (fun w => square (u w)) * Kᴴ ≤ c • (1 : Matrix Z Z ℂ)) :
    ‖(EuclideanSpace.equiv Z ℂ).symm (K *ᵥ applyRows ν u b)‖^2 ≤
      c * ∫ w, ‖b w‖^2 ∂ν := by
  let x := (EuclideanSpace.equiv Z ℂ).symm (K *ᵥ applyRows ν u b)
  have he := (integrated_young hu hb (Kᴴ *ᵥ (K *ᵥ applyRows ν u b)) c).trans
    (add_le_add_left (compressed_form h x) _)
  rw [forward_form] at he
  apply le_of_mul_le_mul_left _ hc
  unfold x at he
  linarith only [he]

end Average

end CircleLists.Ordered
