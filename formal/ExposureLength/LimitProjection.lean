import ExposureLength.LimitRepresentative

/-! Impose a zero evaluation on one unbounded positive form
without losing the uniform estimate on the representatives. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable [FiniteDimensional ℝ E]

def SmallLift (K : Set E) (R : E → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ y : E, ‖y‖ ≤ C * R x ∧
    ∀ f ∈ Submodule.span ℝ (DualFace K R),
      (∀ p ∈ K, 0 ≤ R p + f p) → f y ≤ f x

theorem killed_representative (hr : ∀ x ∈ K, 0 ≤ R x) (hu : h ∉ bounded K R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ y : E, ‖y‖ ≤ C * R x ∧
      h y = 0 ∧ ∀ f ∈ bounded K R, f y = f x := by
  obtain ⟨C,hC,hrep⟩ := small_representative hr
  obtain ⟨v,hv,hv'⟩ := annihilating_point hu
  let A := LinearMap.toContinuousLinearMap h
  have ha : 0 ≤ ‖A‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨(1+‖A‖*‖v‖)*C,mul_pos (add_pos_of_pos_of_nonneg one_pos ha) hC,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := hrep _ hx
  refine ⟨z-h z • v,?_,?_,?_⟩
  · have hb : |h z| ≤ ‖A‖ * ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact A.le_opNorm z
    calc
      _ ≤ ‖z‖ + ‖h z • v‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖A‖ * ‖z‖ * ‖v‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      _ = (1+‖A‖*‖v‖)*‖z‖ := by ring
      _ ≤ _ := by
        rw [mul_assoc (1+‖A‖*‖v‖)]
        exact mul_le_mul_of_nonneg_left hz (add_nonneg one_pos.le ha)
  · rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  intro f hf
  rw [map_sub,map_smul,hv' _ hf,smul_zero,sub_zero,he _ hf]

theorem smallLift_of_bounded (hr : ∀ x ∈ K, 0 ≤ R x)
    (hb : Submodule.span ℝ (DualFace K R) ≤ bounded K R) : SmallLift K R := by
  obtain ⟨c,hc,hrep⟩ := small_representative hr
  refine ⟨c,hc,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hrep _ hx
  exact ⟨y,hy,fun f hf _ => (he _ (hb hf)).le⟩

theorem smallLift_of_axis (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R)
    (hu : h ∉ bounded K R)
    (hsub : Submodule.span ℝ (DualFace K R) ≤
      bounded K R ⊔ Submodule.span ℝ ({h} : Set (E →ₗ[ℝ] ℝ))) : SmallLift K R := by
  obtain ⟨C,hC,hrep⟩ := killed_representative hr hu
  refine ⟨C,hC,?_⟩
  intro x hx
  obtain ⟨y,hy,hz,he⟩ := hrep _ hx
  refine ⟨y,hy,?_⟩
  intro f hf ha
  obtain ⟨b,hb,g,hg,rfl⟩ := Submodule.mem_sup.mp (hsub hf)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
  have hpos := coefficient_nonnegative hh hu hb ha
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hz,smul_zero,add_zero,he _ hb,smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hpos (hh _ hx).1)

end TangentChains.LimitRank
