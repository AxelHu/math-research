import ConditionalPowers.SurjectiveWindow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
open Filter Topology Function
namespace ConditionalPowers.TransverseParameterChart
variable {E Y V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance kernelComplete (P : E→L[ℝ]V) : CompleteSpace P.ker := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact P.isClosed_ker.isComplete.completeSpace_coe

def pre (U : W→L[ℝ](E→L[ℝ]V)) (Q : Y→L[ℝ] E) : W→L[ℝ](Y→L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ Y E V).flip Q).comp U

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem bound (U : W→L[ℝ](E→L[ℝ]V)) (Q : Y→L[ℝ] E) : ‖pre U Q‖≤‖U‖*‖Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg U.opNorm_nonneg Q.opNorm_nonneg)
  intro u
  change ‖(U u).comp Q‖≤_
  calc
    ‖(U u).comp Q‖ ≤ ‖U u‖ * ‖Q‖ := (U u).opNorm_comp_le Q
    _ ≤ (‖U‖ * ‖u‖) * ‖Q‖ := mul_le_mul_of_nonneg_right (U.le_opNorm u) Q.opNorm_nonneg
    _ = _ := by ring

theorem split (U : W→L[ℝ](E→L[ℝ]V)) (P : E→L[ℝ]V) (Tr : E→L[ℝ]Y) (Q : Y→L[ℝ]E) (S : V→L[ℝ]E)
    (hx : ∀ x,x=Q (Tr x)+S (P x)) (hq : Q.adjoint=Tr) :
    (∀ u,U u=((pre U Q) u).comp Tr+((pre U S) u).comp P) ∧
    (∀ u ζ,((pre U Q) u).adjoint ζ=Tr ((U u).adjoint ζ)) := by
  constructor
  · intro u
    apply ContinuousLinearMap.ext
    intro x
    change U u x=U u (Q (Tr x))+U u (S (P x))
    rw [←map_add,←hx x]
  · intro u ζ
    change ((U u).comp Q).adjoint ζ=_
    rw [ContinuousLinearMap.adjoint_comp,hq,ContinuousLinearMap.comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The parameter coordinates really come from the orthonormal kernel
directions. The longitudinal coefficient is uniformly bounded in a whole
neighborhood of the original surjective center. -/
theorem actual (P₀ : E→L[ℝ]V) (onto : Surjective P₀) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ P : E→L[ℝ]V in 𝓝 P₀,∃ S : V→L[ℝ]E, ‖S‖≤C ∧
      ∀ (U : W→L[ℝ](E→L[ℝ]V)),
      (∀ u,U u=((pre U P.ker.subtypeL) u).comp P.ker.orthogonalProjection+((pre U S) u).comp P) ∧
      (∀ u ζ,((pre U P.ker.subtypeL) u).adjoint ζ=P.ker.orthogonalProjection ((U u).adjoint ζ)) ∧
      ‖pre U S‖≤‖U‖*C := by
  obtain ⟨C,hC,H⟩ := SurjectiveWindow.right_inverses P₀ onto
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [H] with P hP
  obtain ⟨S₀,hS₀,hbound⟩ := hP
  obtain ⟨S,hS,hid,hq⟩ := SurjectiveWindow.split P S₀ hS₀
  have HC : ‖S‖≤2*C := hS.trans (by linarith)
  refine ⟨S,HC,?_⟩
  intro U
  obtain ⟨h1,h2⟩ := split U P P.ker.orthogonalProjection P.ker.subtypeL S hid hq
  exact ⟨h1,h2,(bound U S).trans (mul_le_mul_of_nonneg_left HC U.opNorm_nonneg)⟩

#print axioms actual
end ConditionalPowers.TransverseParameterChart
