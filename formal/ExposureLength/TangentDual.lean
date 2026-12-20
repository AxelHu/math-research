import ExposureLength.Exposure

/-! The dual of the closed tangent consists exactly of nonnegative
forms annihilating the marked point. A finite gauge is positive
off the linear part. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K G : Set E} {R : E → ℝ} {x p : E}
    {f : E →ₗ[ℝ] ℝ}

theorem tangent_dual (hc : ConeHyp K) :
    f ∈ DualPos (tangent K p) ↔ f ∈ DualPos K ∧ f p = 0 := by
  refine ⟨fun hf => ⟨fun _ hx => hf _ (into_tangent p hx),zero_axis hf (tangent_axis hc p)⟩,?_⟩
  rintro ⟨hf,he⟩ y hy
  have hn : radial K p ⊆ {x | 0 ≤ f x} := fun _ hx => radial_nonneg hf he _ hx
  exact closure_minimal hn (isClosed_le continuous_const f.continuous_of_finiteDimensional) hy

omit [FiniteDimensional ℝ E] in
theorem tangent_of_normal (hc : ConeHyp K) (he : DualPos (tangent K p) = DualFace K R) :
    tangent K p = polar K R := by
  ext y
  constructor
  · intro hy f hf
    exact (he.ge hf) y hy
  intro hy
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := (tangent_region hc p).separate isClosed_closure hn
  exact hq'.not_ge (hy _ (he.le hq))

theorem strict_axis_form (hg : Region G) (hclosed : IsClosed G) :
    ∃ h ∈ DualPos G, ∀ x ∈ G, h x = 0 ↔ x ∈ axis G := by
  obtain ⟨_,h,_,_,_,he⟩ := finite_gauge (K := G) (N := DualPos G) (fun _ hf => hf)
  have hn : h ∈ DualPos G := by
    intro y hy
    obtain ⟨v,hv,_⟩ := he _ hy
    exact (norm_nonneg v).trans hv
  refine ⟨h,hn,?_⟩
  intro y hy
  refine ⟨fun h0 => (hg.axis_iff hclosed hy).mpr ?_,fun ha => zero_axis hn ha⟩
  obtain ⟨v,hv,heq⟩ := he _ hy
  have hv' := norm_le_zero_iff.mp (hv.trans_eq h0)
  intro f hf
  rw [← heq f hf,hv',map_zero]

theorem axis_of_controls (hc : ConeHyp K) (he : DualPos (tangent K p) = DualFace K R)
    (hh : f ∈ DualFace K R) (hb : Controls K R f) :
    ∀ y ∈ tangent K p, f y = 0 ↔ y ∈ axis (tangent K p) := by
  intro y hy
  refine ⟨fun h0 => ((tangent_region hc p).axis_iff isClosed_closure hy).mpr ?_,
    fun ha => zero_axis (he.ge hh) ha⟩
  intro q hq
  let t := ‖LinearMap.toContinuousLinearMap q‖
  have hg : t • f - q ∈ DualFace K R := by
    intro z hz
    refine ⟨sub_nonneg.mpr ((le_abs_self _).trans (hb q (Submodule.subset_span (he.le hq)) _ hz)),?_⟩
    intro hz'
    rw [LinearMap.sub_apply,LinearMap.smul_apply,(hh z hz).2 hz',(he.le hq z hz).2 hz',
      smul_zero,sub_zero]
  have hu := he.ge hg _ hy
  rw [LinearMap.sub_apply,LinearMap.smul_apply,h0,smul_zero,zero_sub,neg_nonneg] at hu
  exact le_antisymm hu (hq y hy)

end TangentChains.Length
