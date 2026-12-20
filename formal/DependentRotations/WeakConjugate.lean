import DependentRotations.WeakTangentSeq

/-!
# Conjugation preserves the limiting directions and their real span
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E)) {H : Subgroup K} {X : E →L[ℝ] E}

theorem displacement_conj_norm (a x : K) :
    ‖displacement ρ (a*x*a⁻¹)‖ = ‖displacement ρ x‖ := by
  rw [displacement_norm,displacement_norm,← rotation_right ρ a _ 1,inv_mul_cancel_right,
    one_mul,← rotation_left ρ a x 1,mul_one]

theorem displacement_conj (a x : K) :
    displacement ρ (a*x*a⁻¹) = rotationOp ρ a * displacement ρ x * rotationOp ρ a⁻¹ := by
  rw [displacement,displacement,rotationOp_mul,rotationOp_mul,mul_sub,mul_one,
    sub_mul,← rotationOp_mul ρ a a⁻¹,mul_inv_cancel,rotationOp_one]

theorem unitDirection_conj (a x : K) :
    unitDirection (displacement ρ (a*x*a⁻¹)) =
      rotationOp ρ a * unitDirection (displacement ρ x) * rotationOp ρ a⁻¹ := by
  rw [unitDirection,unitDirection,displacement_conj_norm,displacement_conj,
    mul_smul_comm,smul_mul_assoc]

variable {ρ}

theorem tangentUnits_conj [hN : H.Normal] (hX : X ∈ tangentUnits ρ H) (a : K) :
    rotationOp ρ a * X * rotationOp ρ a⁻¹ ∈ tangentUnits ρ H := by
  obtain ⟨u,hp,hu,hv⟩ := limitDirection_seq hX
  let w (i : ℕ) : H := ⟨a*(u i).val*a⁻¹,hN.conj_mem _ (u i).property a⟩
  refine limitDirection_of_seq (f := fun x : H => displacement ρ x.val) (u := w) ?_ ?_ ?_
  · simpa only [w,displacement_conj_norm] using hp
  · simpa only [w,displacement_conj_norm] using hu
  · simp only [w,unitDirection_conj]
    exact (tendsto_const_nhds.mul hv).mul tendsto_const_nhds

theorem tangentPlane_conj [H.Normal] (hX : X ∈ tangentPlane ρ H) (a : K) :
    rotationOp ρ a * X * rotationOp ρ a⁻¹ ∈ tangentPlane ρ H := by
  unfold tangentPlane at hX
  induction hX using Submodule.span_induction with
  | mem X hX => exact Submodule.subset_span (tangentUnits_conj hX a)
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [mul_add,add_mul]
    exact (tangentPlane ρ H).add_mem hX hY
  | smul c X _ hX =>
    rw [mul_smul_comm,smul_mul_assoc]
    exact (tangentPlane ρ H).smul_mem c hX

end DependentRotations.Mixing
