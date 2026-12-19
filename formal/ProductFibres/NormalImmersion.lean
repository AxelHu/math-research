import ProductFibres.NoOpenNormals
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic

/-! At an immersed local patch, an affine space containing all the smooth
normals has dimension *strictly greater* than the parameter rank. This
removes the equal-dimensional edge case in the normal-difference count. -/
noncomputable section
namespace ProductFibres.NormalImmersion
open Set Filter Topology NoOpenNormals
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

omit [CompleteSpace Q] in
theorem regular_parameter_cannot_fill_affine_normals
    (f : P→Q) (z : P) (D : P≃L[ℝ] Q)
    (hD : HasStrictFDerivAt f (D : P→L[ℝ] Q) z)
    (L : Q→L[ℝ] (V→L[ℝ] ℝ)) (b : V→L[ℝ] ℝ)
    (hS : ∀ᶠ y in 𝓝 z,∃ x : V,
      HasFDerivAt (fun w : V=>‖w‖) (L (f y)+b) x ∧
      (∀ w,(L (f y)+b) w≤‖w‖) ∧ (L (f y)+b) x=‖x‖) :
    L=0 := by
  have hE := hD.eventually_right_inverse
  have hS' := hD.localInverse_tendsto.eventually hS
  have hW : ∀ᶠ y in 𝓝 (f z), ∃ x : V,HasFDerivAt (fun w : V=>‖w‖) (L y+b) x ∧
      (∀ w,(L y+b) w≤‖w‖) ∧ (L y+b) x=‖x‖ := by
    filter_upwards [hE,hS'] with y hy h
    simpa only [hy] using h
  rcases mem_nhds_iff.mp hW with ⟨s,hs,ho,hz⟩
  exact affine_normal_image_no_open L b s ho ⟨f z,hz⟩ (fun _ hy=>hs hy)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial P]

theorem immersed_normals_span_strictly_larger
    (normal : P→(V→L[ℝ] ℝ)) (z : P) (A : P→L[ℝ] (V→L[ℝ] ℝ))
    (hD : HasStrictFDerivAt normal A z) (hA : Function.Injective A)
    (S : Submodule ℝ (V→L[ℝ] ℝ))
    (hAff : ∀ᶠ y in 𝓝 z,normal y-normal z∈S)
    (hNorm : ∀ᶠ y in 𝓝 z,∃ x : V,
      HasFDerivAt (fun w : V=>‖w‖) (normal y) x ∧
      (∀ w,normal y w≤‖w‖) ∧ normal y x=‖x‖) :
    Module.finrank ℝ P < Module.finrank ℝ S := by
  by_contra! hLe
  obtain ⟨proj,hProj⟩ := Submodule.ClosedComplemented.of_quotient_finiteDimensional
    (Submodule.closed_of_finiteDimensional S)
  let f y := proj (normal y-normal z)
  let B := proj.comp A
  have hB : HasStrictFDerivAt f B z := proj.hasStrictFDerivAt.comp z (hD.sub_const _)
  have e : (fun y => S.subtypeL (f y)+normal z)=ᶠ[𝓝 z] normal := hAff.mono fun y hy=>by
    change (↑(proj (normal y-normal z)):V→L[ℝ] ℝ)+normal z=normal y
    rw [show proj (normal y-normal z) = (⟨normal y-normal z,hy⟩:S) from hProj (⟨normal y-normal z,hy⟩:S)]
    change (normal y-normal z)+normal z=normal y
    exact sub_add_cancel _ _
  have eD : S.subtypeL.comp B=A :=
    ((S.subtypeL.hasStrictFDerivAt.comp z hB).add_const (normal z)).congr_of_eventuallyEq e |>.hasFDerivAt.unique hD.hasFDerivAt
  have hBi : Function.Injective B := by
    intro x y h
    apply hA
    rw [←eD]
    exact congrArg S.subtypeL h
  have hDim := le_antisymm (LinearMap.finrank_le_finrank_of_injective (f:=B.toLinearMap) hBi) hLe
  let D : P≃L[ℝ] S := (B.toLinearMap.linearEquivOfInjective hBi hDim).toContinuousLinearEquiv
  have hDb : (D : P→L[ℝ] S)=B := rfl
  have hH : ∀ᶠ y in 𝓝 z,∃ x : V,HasFDerivAt (fun w : V=>‖w‖) (S.subtypeL (f y)+normal z) x ∧
      (∀ w,(S.subtypeL (f y)+normal z) w≤‖w‖) ∧ (S.subtypeL (f y)+normal z) x=‖x‖ := by
    filter_upwards [e,hNorm] with y hy hn
    change S.subtypeL (f y)+normal z=normal y at hy
    rwa [hy]
  have hZ := regular_parameter_cannot_fill_affine_normals f z D (hDb.symm ▸ hB) S.subtypeL (normal z) hH
  rw [hZ] at eD
  have hZero : A=0 := by simpa using eD.symm
  obtain ⟨x,hx⟩ := exists_ne (0:P)
  exact hx (hA (by simp only [hZero,ContinuousLinearMap.zero_apply]))

#print axioms regular_parameter_cannot_fill_affine_normals
#print axioms immersed_normals_span_strictly_larger
end ProductFibres.NormalImmersion
