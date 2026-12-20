import DependentRotations.WeakCubic

/-!
# The matrix bracket as a leading term of a group commutator
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

theorem linear_product_defect {V : Type*} [NormedRing V] [NormedAlgebra ℝ V]
    {u v X Y : V} {t : ℝ} (ht : 0 ≤ t) (hX : ‖X‖ = 1) (hv : ‖v‖ ≤ t)
    (hx : ‖u - t • X‖ ≤ 3*t^2) (hy : ‖v - t • Y‖ ≤ 3*t^2) :
    ‖u*v - t^2 • (X*Y)‖ ≤ 6*t^3 := by
  have he : u*v - t^2 • (X*Y) = (u - t • X)*v + (t • X)*(v - t • Y) := by
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  have h := (norm_mul_le _ _).trans (mul_le_mul hx hv (norm_nonneg _) (by positivity))
  have h' := norm_mul_le (t • X) (v - t • Y)
  rw [norm_smul,Real.norm_of_nonneg ht,hX,mul_one] at h'
  apply (add_le_add h (h'.trans (mul_le_mul_of_nonneg_left hy ht))).trans
  exact le_of_eq (by ring)

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K} {X Y : E →L[ℝ] E}

theorem tangent_bracket_leading (hX : X ∈ tangentUnits ρ H) (hY : Y ∈ tangentUnits ρ H)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ a b : H, ‖displacement ρ a.val‖ ≤ t ∧ ‖displacement ρ b.val‖ ≤ t ∧
      ‖displacement ρ ⁅a.val,b.val⁆ - t^2 • (X*Y - Y*X)‖ ≤ 16*t^3 := by
  obtain ⟨a,ha,ha'⟩ := tangent_power hX ht
  obtain ⟨b,hb,hb'⟩ := tangent_power hY ht
  have hu := linear_product_defect ht (limitDirection_norm hX) hb ha' hb'
  have hv := linear_product_defect ht (limitDirection_norm hY) ha hb' ha'
  let u := displacement ρ a.val
  let v := displacement ρ b.val
  have he : u*v - v*u - t^2 • (X*Y - Y*X) =
      (u*v - t^2 • (X*Y)) - (v*u - t^2 • (Y*X)) := by rw [smul_sub]; abel
  refine ⟨a,b,ha,hb,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (u*v - v*u) _).trans
  rw [he]
  apply (add_le_add (displacement_commutator_defect ρ ha hb)
    ((norm_sub_le _ _).trans (add_le_add hu hv))).trans
  exact le_of_eq (by ring)

end DependentRotations.Mixing
