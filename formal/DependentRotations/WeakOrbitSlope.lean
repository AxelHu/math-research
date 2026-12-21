import DependentRotations.WeakConjugationLaw

/-!
# Two-sided first differences of conjugation
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

def shift (g : K) (X : Op) := conjOp ρ g X - X

def slope (g : K) (X : Op) := ‖displacement ρ g‖⁻¹ • shift ρ g X

theorem shift_pair (g : K) (B Z : Op) :
    form (shift ρ g B) (shift ρ g Z) + form B (shift ρ g Z) + form B (shift ρ g⁻¹ Z) = 0 := by
  have h : form (conjOp ρ g B) Z = form B (conjOp ρ g⁻¹ Z) := by
    rw [← conjOp_form ρ g B (conjOp ρ g⁻¹ Z),← conjOp_mul,mul_inv_cancel,conjOp_one]
  simp only [shift,map_sub,LinearMap.sub_apply,conjOp_form,h]
  ring

theorem slope_inverse (g : K) (X : Op) : slope ρ g⁻¹ X = -conjOp ρ g⁻¹ (slope ρ g X) := by
  simp only [slope,shift,displacement_inverse_norm,map_smul,map_sub,← conjOp_mul,
    inv_mul_cancel,conjOp_one,← smul_neg,neg_sub]

theorem slope_scale {g : K} (hp : 0 < ‖displacement ρ g‖) (X : Op) :
    ‖displacement ρ g‖ • slope ρ g X = shift ρ g X := by
  rw [slope,smul_inv_smul₀ hp.ne']

theorem slope_limit {g : ℕ → K} {Y : Op}
    (ht : Tendsto (fun i => ‖displacement ρ (g i)‖) atTop (𝓝 0))
    (hu : Tendsto (fun i => unitDirection (displacement ρ (g i))) atTop (𝓝 Y)) (X : Op) :
    Tendsto (fun i => slope ρ (g i) X) atTop (𝓝 (adj Y X)) ∧
    Tendsto (fun i => slope ρ (g i)⁻¹ X) atTop (𝓝 (-adj Y X)) := by
  have hi : Tendsto (fun i => rotationOp ρ (g i)⁻¹) atTop (𝓝 1) := by
    apply rotation_tendsto_one
    simpa only [displacement_inverse_norm] using ht
  have h := ((hu.mul (tendsto_const_nhds (x := X))).sub
    ((tendsto_const_nhds (x := X)).mul hu)).mul hi
  rw [mul_one] at h
  have h₁ : Tendsto (fun i => slope ρ (g i) X) atTop (𝓝 (adj Y X)) := by
    simpa only [slope,shift,conjOp_apply,adj_apply,conjugate_quotient] using h
  refine ⟨h₁,?_⟩
  have h₂ := ((hi.mul h₁).mul (rotation_tendsto_one ρ ht)).neg
  simpa only [slope_inverse,conjOp_apply,inv_inv,one_mul,mul_one] using h₂

end DependentRotations.Mixing.Single
