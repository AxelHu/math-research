import DependentRotations.WeakCentralizer

/-!
# A dimension argument for spanning by brackets
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tracePairing (T B : Submodule ℝ (E →L[ℝ] E)) : T →ₗ[ℝ] B →ₗ[ℝ] ℝ where
  toFun X := {
    toFun := fun Y => opTrace (X.val * Y.val)
    map_add' := by
      intro U V
      rw [Submodule.coe_add,mul_add,map_add]
    map_smul' := by
      intro c U
      rw [Submodule.coe_smul,mul_smul_comm,map_smul]
      rfl }
  map_add' := by
    intro X Y
    ext U
    change opTrace ((X+Y).val * U.val) = opTrace (X.val * U.val) + opTrace (Y.val * U.val)
    rw [Submodule.coe_add,add_mul,map_add]
  map_smul' := by
    intro c X
    ext U
    change opTrace ((c • X).val * U.val) = c • opTrace (X.val * U.val)
    rw [Submodule.coe_smul,smul_mul_assoc,map_smul]

theorem equal_of_trace_kernel [FiniteDimensional ℝ E] {T B : Submodule ℝ (E →L[ℝ] E)}
    (hB : B ≤ T) (hk : ∀ X ∈ T, (∀ Z ∈ B, opTrace (X*Z) = 0) → X = 0) :
    B = T := by
  have hi : Function.Injective (tracePairing T B) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    apply Subtype.ext
    apply hk _ X.property
    intro Z hZ
    exact DFunLike.congr_fun hx ⟨Z,hZ⟩
  apply Submodule.eq_of_le_of_finrank_le hB
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at h
  exact h

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K) [H.Normal]

theorem plane_eq_of_no_central (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hz : ∀ X ∈ tangentPlane ρ H,
      Subgroup.connectedComponentOfOne K ≤ operatorCentralizer ρ X → X = 0) :
    bracketPlane ρ H = tangentPlane ρ H := by
  apply equal_of_trace_kernel bracketPlane_le_tangent
  exact fun X hx htr => hz X hx (centralizes_component ρ hc hx htr)

end DependentRotations.Mixing
