import ConditionalPowers.OriginalPlaneRank
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalPlaneFunctional
variable {E Y V:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def evalAdj (θ:V):(Y→ₗ[ℝ]V)→ₗ[ℝ]Y:=(LinearMap.applyₗ' ℝ θ).comp (LinearMap.adjoint (𝕜:=ℝ) (E:=Y) (F:=V)).toLinearMap
theorem eval_onto (θ:V) (ht:θ≠0):Surjective (evalAdj (Y:=Y) θ):=by
  intro y
  let T:V→ₗ[ℝ]Y:=(innerₛₗ ℝ θ).smulRight ((‖θ‖^2)⁻¹ • y)
  refine ⟨T.adjoint,?_⟩
  change T.adjoint.adjoint θ=y
  rw [LinearMap.adjoint_adjoint]
  change ⟪θ,θ⟫ • ((‖θ‖^2)⁻¹ • y)=y
  rw [real_inner_self_eq_norm_sq,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr ht)),one_smul]

/-- Applied to the last-coordinate derivative on the projection kernel:
arbitrary perturbation matrices provide *every* frequency vector and
the resulting rank equals the rank of the restricted derivative. -/
theorem rank (J:E→ₗ[ℝ]Y) (θ:V) (ht:θ≠0):
    Module.finrank ℝ (J.adjoint.comp (evalAdj θ)).range=Module.finrank ℝ J.range:=by
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (eval_onto θ ht))]
  exact LinearMap.finrank_range_adjoint J
#print axioms rank
end ConditionalPowers.OriginalPlaneFunctional
