import DependentRotations.WeakSingleLift

/-!
# Local commutator width one for the closed derived group
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

theorem local_of_width_one (hw : WidthOne (bracketPlane ρ H))
    (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ A η : ℝ, 0 ≤ A ∧ 0 < η ∧ LocalBrackets H (rotationDist ρ) 1 A η := by
  let T := bracketPlane ρ H
  obtain ⟨W,hW⟩ := T.exists_isCompl
  let P := (Submodule.IsCompl.projection hW).toContinuousLinearMap
  have hm (X : Op) : P X ∈ T := Submodule.IsCompl.projection_apply_mem hW X
  have hp' (X : Op) (hx : X ∈ T) : P X = X :=
    (Submodule.IsCompl.projection_eq_self_iff hW _).mpr hx
  have hp (X : Op) : P (P X) = P X := hp' _ (hm X)
  obtain ⟨D,hD,hunit⟩ := normalized_width hw
  obtain ⟨C,hc,hl⟩ := hunit.lift hD P hm
  let Q := ContinuousLinearMap.id ℝ (E →L[ℝ] E) - P
  have he (U : E →L[ℝ] E) : Q U = U - P U := rfl
  have hq (U : E →L[ℝ] E) : Q (Q U) = Q U := by
    rw [he,he,map_sub,hp,sub_self,sub_zero]
  have hz (X) (hX : X ∈ tangentUnits ρ H) : Q X = 0 := by
    rw [he,hp' X (ht hX),sub_self]
  obtain ⟨s,hs,hu⟩ := annihilator_small (f := fun x : H => displacement ρ x.val)
    Q hz (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨r,hr,hr',hr₁,hr₂⟩ := small_lift_radius Q hc hs
  have hA : C ≤ 2*(1+‖Q‖)*C := by nlinarith [mul_nonneg (norm_nonneg Q) hc]
  refine ⟨_,r,hc.trans hA,hr,?_⟩
  intro x hx
  rw [← displacement_norm] at hx
  obtain ⟨l,hn,hf,hw,herr⟩ := hl (displacement ρ x.val) (hx.trans hr')
  refine ⟨l,hn,?_,?_⟩
  · rw [← displacement_norm]
    exact hf.mono (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
  · have h := residual_absorption Q hc hr₁ hr₂ hq hu x.property
      (bracketProduct_mem l) hx hw
    rw [he,sub_sub_cancel] at h
    apply h.trans
    rw [← displacement_norm]
    apply (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2*(1+‖Q‖))).trans
    exact le_of_eq (by ring)


theorem derived_local_one [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (hc : ∀ y, Continuous fun g : K => ρ g y) :
    ∃ A η : ℝ, 0 ≤ A ∧ 0 < η ∧ LocalBrackets (closedDerived K) (rotationDist ρ) 1 A η := by
  apply local_of_width_one _ (closedDerived_spanned ρ hc)
  rw [closedDerived_plane_eq ρ hc]
  exact derived_width hc

end DependentRotations.Mixing.Single
