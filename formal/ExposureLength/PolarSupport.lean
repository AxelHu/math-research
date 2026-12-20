import ExposureLength.FacePolar

/-! At a zero in the polar choose a normal whose zero face lies
in the zero face of every other normal there. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g : E →ₗ[ℝ] ℝ} {x : E}

structure MinimalSupport (K : Set E) (R : E → ℝ) (x : E) (g : E →ₗ[ℝ] ℝ) : Prop where
  mem : g ∈ DualFace K R
  zero : g x = 0
  minimal : ∀ f ∈ DualFace K R, f x = 0 → ∀ p ∈ polar K R, g p = 0 → f p = 0

theorem minimal_support [FiniteDimensional ℝ E] (K : Set E) (R : E → ℝ) (x : E) :
    ∃ g, MinimalSupport K R x g := by
  let N := {f ∈ DualFace K R | f x = 0}
  obtain ⟨_,g,_,_,hz,he⟩ := finite_gauge (N := N) (K := polar K R)
    (fun _ hf _ hp => hp _ hf.1)
  refine ⟨g,⟨dual_polar.mp ?_,hz x (fun _ hf => hf.2),?_⟩⟩
  · intro p hp
    obtain ⟨q,hq,_⟩ := he _ hp
    exact (norm_nonneg q).trans hq
  intro f hf hfx p hp hgp
  obtain ⟨q,hq,heq⟩ := he _ hp
  have h0 := norm_le_zero_iff.mp (hq.trans_eq hgp)
  rw [← heq f ⟨hf,hfx⟩,h0,map_zero]

end TangentChains.Depth
