import DependentRotations.WeakVelocity

/-!
# Realizing prescribed velocities at any prescribed vanishing positive scale
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {a b c g : ℕ → K} {s t : ℕ → ℝ}

variable [FiniteDimensional ℝ E]

theorem realize (hx : X ∈ bracketPlane ρ H) (hp : ∀ i, 0 < s i)
    (ht : Tendsto s atTop (𝓝 0)) :
    ∃ u : ℕ → H, (∀ i, ‖displacement ρ (u i).val‖ ≤ s i * ‖X‖) ∧
      Velocity ρ s (fun i => (u i).val) X := by
  by_cases hn : X = 0
  · subst X
    refine ⟨fun _ => 1,fun i => ?_,?_⟩
    · simp [displacement_one]
    · simpa only [Velocity,Subgroup.coe_one,displacement_one,smul_zero] using
        (tendsto_const_nhds (x := (0:Op)) (f := (atTop : Filter ℕ)))
  have hv := bracket_direction hx hn
  choose u hu he using fun i => tangent_power hv
    (mul_nonneg (hp i).le (norm_nonneg X))
  refine ⟨u,hu,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hb (i : ℕ) :
      ‖(s i)⁻¹ • displacement ρ (u i).val - X‖ ≤ 3*s i*‖X‖^2 := by
    have hi := he i
    rw [mul_smul,scale_direction (norm_pos_iff.mpr hn)] at hi
    have hh : (s i)⁻¹ • displacement ρ (u i).val - X =
        (s i)⁻¹ • (displacement ρ (u i).val - s i • X) := by
      rw [smul_sub,inv_smul_smul₀ (hp i).ne']
    rw [hh,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp i)).le]
    apply (mul_le_mul_of_nonneg_left hi (inv_pos.mpr (hp i)).le).trans
    apply le_of_eq
    have := hp i
    field_simp
  have hli : Tendsto (fun i => 3*s i*‖X‖^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((tendsto_const_nhds (x := (3:ℝ))).mul ht).mul (tendsto_const_nhds (x := ‖X‖^2))
  exact squeeze_zero (fun _ => norm_nonneg _) hb hli

end DependentRotations.Mixing.Two
