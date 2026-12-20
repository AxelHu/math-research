import ProjectiveMultipliers.Eigenlines
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Nonreal trace square yields an eigenbasis of determinant one.
The argument uses the two roots of the scalar characteristic polynomial. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

theorem outer_root {t : ℂ} (ht : t^2 ≠ conj (t^2)) :
    ∃ z : ℂ, 1 < ‖z‖ ∧ z^2 ≠ conj (z^2) ∧ z+z⁻¹ = t := by
  let d := (t^2-4)^((2:ℂ)⁻¹)
  have hd : d^2 = t^2-4 := Complex.cpow_ofNat_inv_pow _ 2
  let x := (t+d)/2
  let y := (t-d)/2
  have hxy : x*y = 1 := by
    unfold x y
    linear_combination -hd/4
  have hsum : x+y = t := by unfold x y; ring
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hy : y = x⁻¹ := by
    apply mul_left_cancel₀ hx
    rw [hxy, mul_inv_cancel₀ hx]
  rw [hy] at hsum
  have hnorm : ‖x‖ ≠ 1 := by
    intro he
    apply ht
    rw [← hsum, Complex.inv_eq_conj he, map_pow, map_add, starRingEnd_apply,
      starRingEnd_apply, star_star, add_comm]
  have hr : ∃ z : ℂ, 1 < ‖z‖ ∧ z+z⁻¹ = t := by
    rcases hnorm.lt_or_gt with hlt | hgt
    · refine ⟨x⁻¹,?_,?_⟩
      · rw [norm_inv]
        exact one_lt_inv₀ (norm_pos_iff.mpr hx) |>.mpr hlt
      · rw [inv_inv, add_comm, hsum]
    · exact ⟨x,hgt,hsum⟩
  obtain ⟨z,hz,hs⟩ := hr
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,norm_zero] at hz
    exact (not_lt_of_ge zero_le_one) hz
  refine ⟨z,hz,?_,hs⟩
  apply multiplier_nonreal _ ht
  rw [← hs, ← inv_pow]
  linear_combination 2 * mul_inv_cancel₀ hz₀

private theorem eigvec (X : Lift) {z : ℂ} (hz : z ≠ 0)
    (hs : z+z⁻¹ = (mat X).trace) :
    ∃ v : Vec, v ≠ 0 ∧ mat X *ᵥ v = z • v := by
  have hdet := SpecialLinearGroup.det_coe X
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at hs
  have hd : (mat X - z • (1 : Mat)).det = 0 := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      if_false, if_true, mul_one, mul_zero, sub_zero]
    linear_combination hdet + z*hs - mul_inv_cancel₀ hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
  exact ⟨v,hv,he⟩

private def cols (v w : Vec) : Mat := Matrix.of fun i j => if j = 0 then v i else w i

private theorem cols_det (v w : Vec) : (cols v w).det = wedge v w := by
  simp [Matrix.det_fin_two, cols, wedge, mul_comm]

private theorem cols_action (X : Lift) {v w : Vec} {z : ℂ}
    (hv : mat X *ᵥ v = z • v) (hw : mat X *ᵥ w = z⁻¹ • w) :
    mat X * cols v w = cols v w * diagonal ![z,z⁻¹] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hj : j = 0 ∨ j = 1 :=
    (Fin.forall_fin_two (p := fun j => j = 0 ∨ j = 1)).mpr ⟨Or.inl rfl,Or.inr rfl⟩ j
  rcases hj with rfl | rfl
  · simpa [cols, mulVec, dotProduct, mul_comm z] using congrFun hv i
  · simpa [cols, mulVec, dotProduct, mul_comm z⁻¹] using congrFun hw i

/-- The conjugating matrix can be normalized inside SL₂. -/
theorem eigenbasis (X : Lift) (h : traceSq X ≠ conj (traceSq X)) :
    ∃ (P : Lift) (z : ℂ), 1 < ‖z‖ ∧ z^2 ≠ conj (z^2) ∧
      mat (P⁻¹*X*P) = diagonal ![z,z⁻¹] := by
  obtain ⟨z,hz,hrot,hs⟩ := outer_root h
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he,norm_zero] at hz
    exact (not_lt_of_ge zero_le_one) hz
  have hz' : z ≠ z⁻¹ := by
    apply ne_of_apply_ne (fun t : ℂ => ‖t‖)
    rw [norm_inv]
    exact (lt_trans (inv_lt_one_of_one_lt₀ hz) hz).ne'
  obtain ⟨v,hv,hv'⟩ := eigvec X hz₀ hs
  obtain ⟨w,hw,hw'⟩ := eigvec X (inv_ne_zero hz₀) (by rw [inv_inv, add_comm, hs])
  have hwedge : wedge v w ≠ 0 := by
    intro he
    obtain ⟨a,ha,rfl⟩ := parallel hv hw he
    rw [mulVec_smul, hw', smul_smul, smul_smul] at hv'
    have heq : a*z⁻¹ = z*a := smul_left_injective ℂ hw hv'
    exact hz' (mul_left_cancel₀ ha (by rw [heq, mul_comm a]))
  let u := (wedge v w)⁻¹ • v
  have hdet : (cols u w).det = 1 := by
    rw [cols_det]
    calc
      _ = (wedge v w)⁻¹ * (wedge v w) := by
        simp only [u,wedge,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := inv_mul_cancel₀ hwedge
  let P : Lift := ⟨cols u w,hdet⟩
  have hu : mat X *ᵥ u = z • u := by
    rw [show u = (wedge v w)⁻¹ • v from rfl, mulVec_smul, hv', smul_comm]
  have he : mat X * mat P = mat P * diagonal ![z,z⁻¹] := cols_action X hu hw'
  refine ⟨P,z,hz,hrot,?_⟩
  calc
    _ = mat P⁻¹ * (mat X * mat P) := by
      simp only [mat, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [he, ← Matrix.mul_assoc]
      simp only [mat, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
        Matrix.one_mul]

end ProjectiveMultipliers
