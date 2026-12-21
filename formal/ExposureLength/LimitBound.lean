import ExposureLength.PriceCost

/-! The space of linear forms bounded in absolute value by
a multiple of the reference function. No polyhedrality or
finite maximum representation is assumed. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

def bounded (K : Set E) (R : E → ℝ) : Submodule ℝ (E →ₗ[ℝ] ℝ) where
  carrier := {f | ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, |f x| ≤ c * R x}
  zero_mem' := ⟨0,le_rfl,fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,ha,hf⟩ ⟨b,hb,hg⟩
    refine ⟨a+b,add_nonneg ha hb,fun x hx => ?_⟩
    rw [LinearMap.add_apply,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))
  smul_mem' := by
    rintro t f ⟨c,hc,hf⟩
    refine ⟨|t| * c,mul_nonneg (abs_nonneg t) hc,fun x hx => ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf _ hx) (abs_nonneg _)

theorem bound_iff :
    f ∈ bounded K R ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, |f x| ≤ c * R x := Iff.rfl

theorem normal_bound (hg : g ∈ DualFace K R) (hle : ∀ x ∈ K, g x ≤ R x) :
    g ∈ bounded K R := by
  refine ⟨1,one_pos.le,?_⟩
  intro x hx
  rw [one_mul,abs_of_nonneg (hg _ hx).1]
  exact hle _ hx

theorem not_bound_ratio (hh : h ∈ DualFace K R) (hu : h ∉ bounded K R) :
    UnboundedRatio K R h := by
  intro c hc
  by_contra! hle
  refine hu ⟨c,hc,?_⟩
  intro x hx
  rw [abs_of_nonneg (hh x hx).1]
  exact hle _ hx

theorem coefficient_nonnegative (hh : h ∈ DualFace K R) (hu : h ∉ bounded K R)
    (hb : f ∈ bounded K R) {c : ℝ}
    (ha : ∀ x ∈ K, 0 ≤ R x + (f + c • h) x) : 0 ≤ c := by
  by_contra! hneg
  obtain ⟨b,hb,hf⟩ := bound_iff.mp hb
  have hp := neg_pos.mpr hneg
  obtain ⟨x,hx,hx'⟩ := not_bound_ratio hh hu ((1+b)/(-c))
    (div_nonneg (add_nonneg one_pos.le hb) hp.le)
  rw [div_mul_eq_mul_div,(div_lt_iff₀ hp)] at hx'
  have hv := ha x hx
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hv
  linarith only [hv,hx',(le_abs_self _).trans (hf x hx)]

end TangentChains.LimitRank
