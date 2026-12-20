import DependentRotations.WeakBracketClosed

/-!
# The real tangent span consists of skew operators
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K} {X : E →L[ℝ] E}

def SkewReal (X : E →L[ℝ] E) : Prop :=
  ∀ x y : E, inner ℝ (X x) y + inner ℝ x (X y) = 0

theorem unitDirection_inner (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (g : K) (x y : E) :
    inner ℝ (unitDirection (displacement ρ g) x) (rotationOp ρ g y) +
      inner ℝ x (unitDirection (displacement ρ g) y) = 0 := by
  rw [unitDirection,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_right,← mul_add]
  suffices inner ℝ (ρ g x - x) (ρ g y) + inner ℝ x (ρ g y - y) = 0 by
    exact mul_eq_zero_of_right _ this
  rw [inner_sub_left,inner_sub_right,(ρ g).inner_map_map]
  ring

theorem tangentUnit_skew (hx : X ∈ tangentUnits ρ H) : SkewReal X := by
  obtain ⟨u,_,hu,hv⟩ := limitDirection_seq hx
  have ht (x : E) : Continuous (fun f : E →L[ℝ] E => f x) := by fun_prop
  have hg := rotation_tendsto_one ρ (g := fun i => (u i).val) hu
  intro x y
  have h₁ := (((ht x).tendsto X).comp hv).inner (𝕜 := ℝ) (((ht y).tendsto 1).comp hg)
  have h₂ := (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).inner
    (𝕜 := ℝ) (((ht y).tendsto X).comp hv)
  apply tendsto_nhds_unique (h₁.add h₂)
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  exact Eventually.of_forall fun i => (unitDirection_inner ρ (u i).val x y).symm

theorem tangentPlane_skew (hx : X ∈ tangentPlane ρ H) : SkewReal X := by
  unfold tangentPlane at hx
  induction hx using Submodule.span_induction with
  | mem X h => exact tangentUnit_skew h
  | zero => intro x y; simp
  | add X Y _ _ hX hY =>
    intro x y
    simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
    linarith [hX x y,hY x y]
  | smul c X _ hX =>
    intro x y
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_right,← mul_add,hX x y,mul_zero]

end DependentRotations.Mixing
