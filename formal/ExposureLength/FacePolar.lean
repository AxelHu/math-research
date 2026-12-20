import TangentChains.BoundedContacts

/-! Work on the polar of the zero set's normal cone. It is enough
to impose the original finite list outside the common lineality
space of the normal forms. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Sections
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h : E →ₗ[ℝ] ℝ}

def polar (K : Set E) (R : E → ℝ) :=
  {x | ∀ f ∈ DualFace K R, 0 ≤ f x}

def flat (K : Set E) (R : E → ℝ) : Submodule ℝ E where
  carrier := {x | ∀ f ∈ DualFace K R, f x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add,hx f hf,hy f hf,add_zero]
  smul_mem' := by
    intro c x hx f hf
    rw [map_smul,hx f hf,smul_zero]

theorem polar_mem {x : E} (hx : x ∈ K) : x ∈ polar K R :=
  fun _ hf => (hf x hx).1

theorem polar_zero (K : Set E) (R : E → ℝ) : (0 : E) ∈ polar K R :=
  fun _ _ => (map_zero _).ge

theorem polar_add {x y : E} (hx : x ∈ polar K R) (hy : y ∈ polar K R) :
    x + y ∈ polar K R := by
  intro f hf
  rw [map_add]
  exact add_nonneg (hx _ hf) (hy _ hf)

theorem polar_scale {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : x ∈ polar K R) :
    t • x ∈ polar K R := by
  intro f hf
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ht (hx _ hf)

theorem polar_convex (K : Set E) (R : E → ℝ) : Convex ℝ (polar K R) :=
  fun _ hx _ hy _ _ ha hb _ => polar_add (polar_scale ha hx) (polar_scale hb hy)

theorem dual_polar : g ∈ DualPos (polar K R) ↔ g ∈ DualFace K R := by
  constructor
  · intro hg p hp
    have hn := hg p (polar_mem hp)
    refine ⟨hn,fun hz => le_antisymm ?_ hn⟩
    have hv : -p ∈ polar K R := by
      intro f hf
      rw [map_neg,(hf p hp).2 hz,neg_zero]
    simpa only [map_neg,neg_nonneg] using hg (-p) hv
  exact fun hg _ hx => hx _ hg

variable [FiniteDimensional ℝ E]

theorem polar_closed (K : Set E) (R : E → ℝ) : IsClosed (polar K R) := by
  simp only [polar,Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)

def Representatives (K : Set E) (R : E → ℝ) (h : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ p ∈ K, ∃ q, ‖q‖ ≤ h p ∧ ∀ f ∈ DualFace K R, f q = f p

theorem representatives (K : Set E) (R : E → ℝ) :
    ∃ h ∈ DualFace K R, Representatives K R h := by
  obtain ⟨_,h,_,_,hz,he⟩ := finite_gauge (N := DualFace K R) (K := K)
    (fun _ hf p hp => (hf p hp).1)
  refine ⟨h,?_,he⟩
  intro p hp
  obtain ⟨q,hq,_⟩ := he _ hp
  exact ⟨(norm_nonneg q).trans hq,fun he' => hz p fun f hf => (hf p hp).2 he'⟩

theorem Representatives.controls (he : Representatives K R h) : Controls K R h := by
  intro f hf p hp
  obtain ⟨q,hq,heq⟩ := he p hp
  have hi : f q = f p := by
    induction hf using Submodule.span_induction with
    | mem x hx => exact heq x hx
    | zero => rfl
    | add x y _ _ ix iy => rw [LinearMap.add_apply,LinearMap.add_apply,ix,iy]
    | smul a x _ ih => rw [LinearMap.smul_apply,LinearMap.smul_apply,ih]
  rw [← hi,← Real.norm_eq_abs]
  exact ((LinearMap.toContinuousLinearMap f).le_opNorm q).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _))

end TangentChains.Depth
