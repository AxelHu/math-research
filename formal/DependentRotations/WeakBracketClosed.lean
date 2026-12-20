import DependentRotations.WeakConjugate

/-!
# Closure under brackets by a difference quotient of conjugations
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K} {X Y : E →L[ℝ] E}

theorem conjugate_quotient (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (g : K) (Y : E →L[ℝ] E) :
    (unitDirection (displacement ρ g)*Y - Y*unitDirection (displacement ρ g)) *
        rotationOp ρ g⁻¹ =
      ‖displacement ρ g‖⁻¹ • (rotationOp ρ g * Y * rotationOp ρ g⁻¹ - Y) := by
  have he : displacement ρ g * Y - Y * displacement ρ g =
      rotationOp ρ g * Y - Y * rotationOp ρ g := by
    rw [displacement,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [unitDirection,smul_mul_assoc,mul_smul_comm,← smul_sub,he,smul_mul_assoc,sub_mul,
    mul_assoc Y,← rotationOp_mul,mul_inv_cancel,rotationOp_one,mul_one]

theorem tangent_bracket_mem [FiniteDimensional ℝ E] [H.Normal]
    (hX : X ∈ tangentUnits ρ H) (hY : Y ∈ tangentPlane ρ H) :
    X*Y - Y*X ∈ tangentPlane ρ H := by
  obtain ⟨u,_,hu,hv⟩ := limitDirection_seq hX
  have hm : Tendsto (fun n => rotationOp ρ (u n).val⁻¹) atTop (𝓝 1) := by
    apply rotation_tendsto_one
    simpa only [displacement_inverse_norm] using hu
  have ht := ((hv.mul (tendsto_const_nhds (x := Y))).sub
    ((tendsto_const_nhds (x := Y)).mul hv)).mul hm
  rw [mul_one] at ht
  apply (tangentPlane ρ H).closed_of_finiteDimensional.mem_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  change (unitDirection (displacement ρ (u n).val) * Y -
    Y * unitDirection (displacement ρ (u n).val)) * rotationOp ρ (u n).val⁻¹ ∈ tangentPlane ρ H
  rw [conjugate_quotient]
  exact (tangentPlane ρ H).smul_mem _ ((tangentPlane ρ H).sub_mem
    (tangentPlane_conj hY _) hY)

theorem bracketPlane_le_tangent [FiniteDimensional ℝ E] [H.Normal] :
    bracketPlane ρ H ≤ tangentPlane ρ H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨X,hX,Y,hY,rfl⟩
  exact tangent_bracket_mem hX (Submodule.subset_span hY)

end DependentRotations.Mixing
