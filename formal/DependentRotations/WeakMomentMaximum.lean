import DependentRotations.WeakMoment

/-!
# The second extremum on the sphere of an adjoint image
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

variable [FiniteDimensional ℝ E]

theorem form_continuous : Continuous fun p : Op × Op => form p.1 p.2 := by
  have h : Continuous fun p : Op × Op => p.1 * p.2 := continuous_fst.mul continuous_snd
  exact ((opTrace (E := E)).continuous_of_finiteDimensional.comp h).neg

theorem moment_continuous (B U : Op) : Continuous fun Y => moment B Y U := by
  have hc (X : Op) : Continuous fun Y => adj Y X := by
    simp only [adj_apply]
    fun_prop
  exact form_continuous.comp ((hc B).prodMk (hc U))

theorem Plane.max_moment (h : Plane T) (hb : B ∈ T) (hn : B ≠ 0) (U : Op) :
    ∃ Y ∈ image T B, Y ≠ 0 ∧ ∃ c : ℝ, moment B Y U = c * form Y Y ∧
      ∀ X ∈ image T B, moment B X U ≤ c * form X X := by
  let S := (Metric.sphere (0:Op) 1) ∩ (image T B : Set Op)
  have hs : IsCompact S :=
    (isCompact_sphere (0:Op) 1).inter_right (image T B).closed_of_finiteDimensional
  have hu (X : Op) (hx : X ∈ image T B) (hx' : X ≠ 0) : unitDirection X ∈ S :=
    ⟨mem_sphere_zero_iff_norm.mpr (unitDirection_norm (norm_pos_iff.mpr hx')),
      (image T B).smul_mem _ hx⟩
  have he : S.Nonempty := by
    obtain ⟨X,hx,hx'⟩ := h.nonzero_image hb hn
    exact ⟨_,hu X hx hx'⟩
  have hne (X : Op) (hx : X ∈ S) : X ≠ 0 := by
    have hh : ‖X‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
    exact norm_pos_iff.mp (by rw [hh]; norm_num)
  have hp (X : Op) (hx : X ∈ S) : 0 < form X X :=
    form_positive (h.skew (h.image_le hb hx.2)) (hne X hx)
  have hf : ContinuousOn (fun X => moment B X U / form X X) S :=
    (moment_continuous B U).continuousOn.div
      (form_continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
      (fun X hx => (hp X hx).ne')
  obtain ⟨Y,hy,hm⟩ := hs.exists_isMaxOn he hf
  let c := moment B Y U / form Y Y
  refine ⟨Y,hy.2,hne Y hy,c,(div_mul_cancel₀ _ (hp Y hy).ne').symm,?_⟩
  intro X hx
  by_cases hz : X = 0
  · simp [hz,moment]
  have hu' := hu X hx hz
  have hi : moment B (unitDirection X) U ≤ c * form (unitDirection X) (unitDirection X) :=
    (div_le_iff₀ (hp _ hu')).mp (hm hu')
  rw [unitDirection,moment_smul,form_smul,mul_left_comm c] at hi
  exact le_of_mul_le_mul_left hi (by have := norm_pos_iff.mpr hz; positivity)

end DependentRotations.Mixing.Single
