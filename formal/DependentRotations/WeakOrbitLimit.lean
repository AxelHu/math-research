import DependentRotations.WeakOrbitDifference

/-!
# Passing both orbit inequalities to a limiting unit direction
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {B : E →L[ℝ] E} {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

variable [FiniteDimensional ℝ E]

theorem form_limit {f g : ℕ → Op} (hf : Tendsto f atTop (𝓝 X))
    (hg : Tendsto g atTop (𝓝 Y)) :
    Tendsto (fun i => form (f i) (g i)) atTop (𝓝 (form X Y)) := by
  simp only [form_apply]
  have hm : Tendsto (fun i => f i * g i) atTop (𝓝 (X * Y)) := hf.mul hg
  exact (((opTrace (E := E)).continuous_of_finiteDimensional.tendsto _).comp hm).neg

theorem unit_minimum (hr : ∀ g : H, Rise P B (shift ρ g.val Z))
    (hy : Y ∈ tangentUnits ρ H) :
    form B (adj Y Z) = 0 ∧ moment B Y Z ≤ form (P (adj Y Z)) (P (adj Y Z)) := by
  obtain ⟨u,hp,ht,hu⟩ := limitDirection_seq hy
  obtain ⟨hz,hi⟩ := slope_limit ρ (g := fun i => (u i).val) ht hu Z
  have hb := (slope_limit ρ (g := fun i => (u i).val) ht hu B).1
  have hf := (P.continuous.tendsto _).comp hz
  have hg := (P.continuous.tendsto _).comp hi
  have h₁ := form_limit (tendsto_const_nhds (x := B)) hz
  have h₂ := form_limit (tendsto_const_nhds (x := B)) hi
  have h₃ := form_limit hf hf
  have h₄ := form_limit hg hg
  have h₅ := form_limit hb hz
  have hpos := ge_of_tendsto' ((tendsto_const_nhds (x := (2:ℝ))).mul h₁ |>.add (ht.mul h₃))
    (fun i => (hr (u i)).first (hp i))
  have hneg := ge_of_tendsto' ((tendsto_const_nhds (x := (2:ℝ))).mul h₂ |>.add (ht.mul h₄))
    (fun i => by
      have h := (hr (u i)⁻¹).first (by
        change 0 < ‖displacement ρ (u i).val⁻¹‖
        rw [displacement_inverse_norm]
        exact hp i)
      simpa only [Subgroup.coe_inv,displacement_inverse_norm,Function.comp_apply] using h)
  have hh := le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds (x := (2:ℝ))).mul h₅) (h₃.add h₄)
    (fun i => (hr (u i)).second (hr (u i)⁻¹) (hp i))
  simp only [map_neg,LinearMap.neg_apply,neg_neg] at hneg hh
  constructor
  · linarith
  · unfold moment
    linarith

end DependentRotations.Mixing.Single
