import TangentChains.Subaverage

/-! A nontrivial nonnegative supporting combination for a
nonnegative maximum with a positive zero-face witness. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K : Set E} {h g : E →ₗ[ℝ] ℝ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem unit_support (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hh : h ∈ DualFace K R) (hp : ∃ p ∈ K, 0 < h p) :
    ∃ a ∈ stdSimplex ℝ ι, average F a ∈ DualFace K R ∧ ∃ p ∈ K, average F a p = 1 := by
  obtain ⟨s,_,hy,hw⟩ := minimal_cover _ _ _ (live_cover hc hm hr hh)
  obtain ⟨x,hx,hv⟩ := hp
  obtain ⟨i,_⟩ := hy x ⟨hx,hv⟩
  letI : Nonempty s := ⟨i⟩
  let G (j : s) := F j
  obtain ⟨z,hz,he⟩ := positive_pivots (F := G) (positive_operations hc h) hy hw
  have hpos : PositiveCover K G h := fun _ hk ht => hy _ ⟨hk,ht⟩
  have hn : h ∈ DualPos K := fun _ hk => (hh _ hk).1
  obtain ⟨T,ht⟩ := maximum_exists K G
  have ht' := cover_nonnegative hc hn ⟨x,hx,hv⟩ hpos ht
  obtain ⟨b,hb,hg⟩ := multiplier hc G fun p hk => by
    obtain ⟨j,hj⟩ := (ht _ hk).2
    exact ⟨j,(ht' _ hk).trans_eq hj.symm⟩
  obtain ⟨a,ha,heq⟩ := lift_average F hb
  refine ⟨a,ha,?_,?_⟩
  · intro p hk
    have h0 : 0 ≤ average F a p := by rw [heq,average_eval]; exact hg p hk
    exact ⟨h0,fun h1 => le_antisymm ((average_le ha hm hk).trans_eq h1) h0⟩
  rw [heq]
  exact unit_point hc (fun i => (hz i).1) he hb

end TangentChains.Sections
