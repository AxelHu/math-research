import ConditionalPowers.SurjectiveWindow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
open Function Filter Topology
namespace ConditionalPowers.FixedKernelFrame
variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
abbrev Coord (F V : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] := EuclideanSpace ℝ (Fin (Module.finrank ℝ F-Module.finrank ℝ V))

local instance kernelComplete (P : F→L[ℝ]V) : CompleteSpace P.ker := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ V] in
theorem dimension (P : F→L[ℝ]V) (hs : Surjective P) :
    Module.finrank ℝ P.ker=Module.finrank ℝ F-Module.finrank ℝ V := by
  have h := P.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  change Module.finrank ℝ V+Module.finrank ℝ P.ker=Module.finrank ℝ F at h
  omega

set_option backward.isDefEq.respectTransparency false in
/-- All nearby kernels use THE SAME Euclidean target, hence the band
constants may be selected before the center. No continuity of a moving
orthonormal basis is asserted or required. -/
theorem nearby (P₀ : F→L[ℝ]V) (onto : Surjective P₀) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ P : F→L[ℝ]V in 𝓝 P₀,
      ∃ (R : F→L[ℝ] Coord F V) (Q : Coord F V→L[ℝ] F) (S : V→L[ℝ] F),
      ‖R‖≤1 ∧ ‖Q‖≤1 ∧ ‖S‖≤C ∧ Q.adjoint=R ∧
        (∀ x,x=Q (R x)+S (P x)) ∧ ∀ x,‖R x‖=‖P.ker.orthogonalProjection x‖ := by
  obtain ⟨C,hC,H⟩ := SurjectiveWindow.right_inverses P₀ onto
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [H] with P hP
  obtain ⟨S₀,hrt,hS₀⟩ := hP
  have hs : Surjective P := fun x=>⟨S₀ x,congrArg (fun A : V→L[ℝ]V=>A x) hrt⟩
  let B := (stdOrthonormalBasis ℝ P.ker).reindex (finCongr (dimension P hs))
  let E : P.ker ≃ₗᵢ[ℝ] Coord F V := B.repr
  let R : F→L[ℝ] Coord F V := (E : P.ker→L[ℝ] Coord F V).comp P.ker.orthogonalProjection
  let Q : Coord F V→L[ℝ] F := P.ker.subtypeL.comp (E.symm : Coord F V→L[ℝ] P.ker)
  obtain ⟨S,hS,hid,hq⟩ := SurjectiveWindow.split P S₀ hrt
  refine ⟨R,Q,S,?_,?_,hS.trans (by linarith),?_,?_,?_⟩
  · apply R.opNorm_le_bound zero_le_one
    intro x
    change ‖E (P.ker.orthogonalProjection x)‖≤_
    rw [E.norm_map,one_mul]
    exact P.ker.norm_orthogonalProjection_apply_le x
  · apply Q.opNorm_le_bound zero_le_one
    intro x
    change ‖E.symm x‖≤_
    rw [E.symm.norm_map,one_mul]
  · dsimp only [Q,R]
    rw [ContinuousLinearMap.adjoint_comp,E.symm.adjoint_eq_symm,hq]
    rfl
  · intro x
    change x=(E.symm (E (P.ker.orthogonalProjection x)) : P.ker).val+S (P x)
    rw [E.symm_apply_apply]
    exact hid x
  · intro x
    exact E.norm_map _
#print axioms nearby
end ConditionalPowers.FixedKernelFrame
