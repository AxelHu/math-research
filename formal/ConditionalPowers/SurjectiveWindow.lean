import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic
noncomputable section
open Filter Topology Function Set
namespace ConditionalPowers.SurjectiveWindow
variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ F] in
/-- On a neighborhood of a surjection one has a single norm bound on
right inverses, rather than an independent unbounded choice per center. -/
theorem right_inverses (P₀ : F→L[ℝ] V) (onto : Surjective P₀) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ P : F→L[ℝ]V in 𝓝 P₀,∃ S : V→L[ℝ] F,
      P.comp S=ContinuousLinearMap.id ℝ V ∧ ‖S‖≤C := by
  obtain ⟨s,hs⟩ := P₀.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let S₀ : V→L[ℝ] F := s.toContinuousLinearMap
  let f := fun P:F→L[ℝ] V=>P.comp S₀
  have h1 : f P₀=(1:V→L[ℝ]V) := ContinuousLinearMap.ext fun x=>LinearMap.ext_iff.mp hs x
  have hfc : Continuous f := continuous_id.clm_comp continuous_const
  have hunit : ∀ᶠ P in 𝓝 P₀, IsUnit (f P) := (Units.isOpen.preimage hfc).mem_nhds (by change IsUnit (f P₀); rw [h1];exact isUnit_one)
  have hc : ContinuousAt (fun P=>Ring.inverse (f P)) P₀ := by
    have h' : ContinuousAt Ring.inverse (f P₀) := by
      rw [h1]
      exact NormedRing.inverse_continuousAt (1 : (V→L[ℝ]V)ˣ)
    exact h'.comp hfc.continuousAt
  let B := ‖(1:V→L[ℝ]V)‖+1
  have hB : ∀ᶠ P in 𝓝 P₀,‖Ring.inverse (f P)‖<B := hc.norm (Iio_mem_nhds (by simp [h1,B]))
  refine ⟨‖S₀‖*B,by dsimp [B];positivity,?_⟩
  filter_upwards [hunit,hB] with P hp hn
  refine ⟨S₀.comp (Ring.inverse (f P)),?_,(S₀.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _))⟩
  exact ContinuousLinearMap.ext fun x=>congrArg (fun A : V→L[ℝ]V=>A x) (Ring.mul_inverse_cancel (f P) hp)

local instance kernelComplete (P : F→L[ℝ]V) : CompleteSpace P.ker := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

omit [FiniteDimensional ℝ V] in
set_option backward.isDefEq.respectTransparency false in
/-- Specialize a uniformly bounded right inverse to the actual orthogonal
transverse coordinates of each center. This keeps the parameter tube equal
to T(U*theta); no oblique projection may silently replace it. -/
theorem split (P : F→L[ℝ] V) (S₀ : V→L[ℝ] F) (right : P.comp S₀=ContinuousLinearMap.id ℝ V) :
    ∃ S : V→L[ℝ] F, ‖S‖≤2*‖S₀‖ ∧
      (∀ x : F,x=P.ker.subtypeL (P.ker.orthogonalProjection x)+S (P x)) ∧ P.ker.subtypeL.adjoint=P.ker.orthogonalProjection := by
  let S := ((ContinuousLinearMap.id ℝ F)-P.ker.starProjection).comp S₀
  refine ⟨S,?_,?_,P.ker.adjoint_subtypeL⟩
  · apply S.opNorm_le_bound (by positivity)
    intro x
    change ‖S₀ x-P.ker.starProjection (S₀ x)‖≤_
    have h₁ := P.ker.norm_starProjection_apply_le (S₀ x)
    have h₂ := S₀.le_opNorm x
    exact (norm_sub_le _ _).trans (by linarith)
  · intro x
    have hk : x-S₀ (P x)∈P.ker := by
      change P (x-S₀ (P x))=0
      rw [map_sub,show P (S₀ (P x))=P x from congrArg (fun A : V→L[ℝ] V=>A (P x)) right,sub_self]
    have h := P.ker.starProjection_eq_self_iff.mpr hk
    rw [map_sub] at h
    change x=P.ker.starProjection x+(S₀ (P x)-P.ker.starProjection (S₀ (P x)))
    calc
      x = (x-S₀ (P x))+S₀ (P x) := (sub_add_cancel _ _).symm
      _ = _ := by rw [←h];abel

#print axioms right_inverses
#print axioms split
end ConditionalPowers.SurjectiveWindow
