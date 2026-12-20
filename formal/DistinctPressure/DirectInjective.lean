import DistinctPressure.DirectRigidity
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Set Filter
open scoped Topology

namespace DistinctPressure

variable {K : Set ℝ} {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {g : ι → ℝ → ℝ} {T : ι → V →ₗ[ℝ] V} {G : GermFields K V}

private theorem image_contains_interval (h : DilationModel K g) (i : ι) :
    ∃ x : ℝ, x ∈ K ∧ g i '' K ∈ 𝓝 x := by
  have hnon : ∃ y ∈ K, g i y ≠ g i 0 := by
    by_contra! hconst
    have hz := h.zero
    have hg := (differentiableAt_of_deriv_ne_zero (h.regular i 0 hz)).hasDerivAt
    have hc := (hasDerivAt_const (0 : ℝ) (g i 0)).hasDerivWithinAt.congr_of_mem hconst hz
    exact h.regular i 0 hz ((hg.hasDerivWithinAt.derivWithin (h.uniqueDiff 0 hz)).symm.trans
      (hc.derivWithin (h.uniqueDiff 0 hz)))
  obtain ⟨y, hy, hne⟩ := hnon
  have hf : ContinuousOn (g i) K := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (h.regular i t ht)).continuousAt.continuousWithinAt
  have hc := (h.convex.isPreconnected.image (g i) hf).ordConnected
  have hn : ∃ a ∈ g i '' K, ∃ b ∈ g i '' K, a < b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, mem_image_of_mem _ hy, _, mem_image_of_mem _ h.zero, hlt⟩
    · exact ⟨_, mem_image_of_mem _ h.zero, _, mem_image_of_mem _ hy, hgt⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  have hxK : g i '' K ∈ 𝓝 x := mem_of_superset (Icc_mem_nhds hx hx') (hc.out ha hb)
  exact ⟨x, (h.maps i).image_subset (mem_of_mem_nhds hxK), hxK⟩

/-- Analytic continuation makes every pullback injective, even for
branches whose images are strict subintervals. -/
theorem DilationModel.injective (h : DilationModel K g)
    (hT : PullsBack G T g) (i : ι) : Function.Injective (T i) := by
  intro v w he
  obtain ⟨x, hx, hxK⟩ := image_contains_interval h i
  have hf : G.f v =ᶠ[𝓝 x] G.f w := by
    filter_upwards [hxK] with z hz
    obtain ⟨t, ht, rfl⟩ := hz
    apply (div_left_inj' (h.regular i t ht)).mp
    rw [← hT i v t ht, ← hT i w t ht, he]
  have heq := (G.analytic v).eqOn_of_preconnected_of_eventuallyEq (G.analytic w)
    h.convex.isPreconnected hx hf
  apply G.faithful
  ext y
  rw [G.agree, G.agree]
  exact heq y.property

end DistinctPressure
