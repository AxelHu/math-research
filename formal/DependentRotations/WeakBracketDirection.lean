import DependentRotations.WeakUnitEstimate

/-!
# Every unit vector of the bracket plane is already a limiting direction
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

theorem bracket_unit (hx : X ∈ bracketPlane ρ H) (hn : ‖X‖ = 1) :
    X ∈ tangentUnits ρ H := by
  obtain ⟨P,_,hp,A,ha,hl⟩ := projection_lift ρ H
  intro ε he
  obtain ⟨t,ht,ht',hs,hu,hv⟩ := small_scale ha he
  have hm : ‖t • X‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hn,mul_one]
  obtain ⟨l,_,_,hw,hz⟩ := hl _ (hm.trans_le ht')
  rw [hm] at hw hz
  rw [hp _ ((bracketPlane ρ H).smul_mem t hx)] at hz
  have h₁ : A*t*Real.sqrt t < t := by nlinarith [mul_lt_mul_of_pos_left hu ht]
  have h₂ : 2 * ‖displacement ρ (bracketProduct l) - t • X‖ < t*ε := by
    nlinarith [mul_lt_mul_of_pos_left hv ht]
  obtain ⟨hd,hd'⟩ := normalize_error hn ht (hz.trans_lt h₁) h₂
  exact ⟨⟨_,bracketProduct_mem l⟩,hd,hw.trans_lt hs,hd'⟩

theorem bracket_direction (hx : X ∈ bracketPlane ρ H) (hn : X ≠ 0) :
    unitDirection X ∈ tangentUnits ρ H :=
  bracket_unit ((bracketPlane ρ H).smul_mem _ hx) (unitDirection_norm (norm_pos_iff.mpr hn))

end DependentRotations.Mixing.Single
