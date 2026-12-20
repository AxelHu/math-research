import ExposureLength.Region

/-! Actual radial directions and the closed tangent cone.
Normal forms are taken nonnegative on the cone. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K G : Set E} {x p : E} {f : E →ₗ[ℝ] ℝ}

def radial (K : Set E) (p : E) : Set E :=
  {v | ∃ k ∈ K, ∃ t : ℝ, v = k + t • p}

def tangent (K : Set E) (p : E) := closure (radial K p)

theorem into_radial (p : E) (hx : x ∈ K) : x ∈ radial K p :=
  ⟨x,hx,0,by rw [zero_smul,add_zero]⟩

theorem into_tangent (p : E) (hx : x ∈ K) : x ∈ tangent K p :=
  subset_closure (into_radial p hx)

theorem radial_region (hc : ConeHyp K) (p : E) : Region (radial K p) := by
  refine ⟨into_radial p hc.zero,?_,?_⟩
  · rintro _ _ ⟨u,hu,a,rfl⟩ ⟨v,hv,b,rfl⟩
    exact ⟨u+v,hc.add hu hv,a+b,by rw [add_smul]; abel⟩
  rintro t _ ht ⟨u,hu,a,rfl⟩
  exact ⟨t • u,hc.scale ht hu,t*a,by rw [smul_add,mul_smul]⟩

theorem tangent_region (hc : ConeHyp K) (p : E) : Region (tangent K p) :=
  (radial_region hc p).close

theorem radial_axis (hc : ConeHyp K) (p : E) : p ∈ axis (radial K p) :=
  ⟨⟨0,hc.zero,1,by simp⟩,⟨0,hc.zero,-1,by simp⟩⟩

theorem tangent_axis (hc : ConeHyp K) (p : E) : p ∈ axis (tangent K p) :=
  ⟨subset_closure (radial_axis hc p).1,subset_closure (radial_axis hc p).2⟩

theorem radial_nonneg (hf : f ∈ DualPos K) (he : f p = 0) : f ∈ DualPos (radial K p) := by
  rintro _ ⟨v,hv,t,rfl⟩
  rw [map_add,map_smul,he,smul_zero,add_zero]
  exact hf _ hv

theorem radial_restrict (hg : Region G) (hp : p ∈ axis G)
    (hx : x ∈ radial K p ∩ G) :
    ∃ k ∈ K ∩ G, ∃ t : ℝ, x = k + t • p := by
  obtain ⟨⟨k,hk,t,rfl⟩,hx'⟩ := hx
  have hm : -(t • p) ∈ G := by
    rcases le_total 0 t with h|h
    · rw [← smul_neg]
      exact hg.scale h hp.2
    rw [← neg_smul]
    exact hg.scale (neg_nonneg.mpr h) hp.1
  exact ⟨k,⟨hk,by simpa using hg.add hx' hm⟩,t,rfl⟩

theorem nonneg_of_dense [FiniteDimensional ℝ E] (hg : Region G)
    (hp : p ∈ axis G) (hd : G ⊆ closure (radial K p ∩ G))
    (hf : f ∈ DualPos (K ∩ G)) (he : f p = 0) : f ∈ DualPos G := by
  have hn : radial K p ∩ G ⊆ {x | 0 ≤ f x} := by
    intro x hx
    exact radial_nonneg hf he x (radial_restrict hg hp hx)
  intro x hx
  exact closure_minimal hn (isClosed_le continuous_const f.continuous_of_finiteDimensional) (hd hx)

end TangentChains.Length
