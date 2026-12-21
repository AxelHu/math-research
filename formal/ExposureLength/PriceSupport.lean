import ExposureLength.PriceMean

/-! An independent sublist from the original family majorizes
a specified limiting support. No auxiliary form is appended. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable [Fintype ι] [FiniteDimensional ℝ E] {R : E → ℝ} {g : E →ₗ[ℝ] ℝ}

theorem support_anchor (hm : MaximumOn K F R) (hr : ∀ y ∈ K, 0 ≤ R y)
    (hg : g ∈ DualFace K R) (hh : g ∈ convexHull ℝ (Set.range F))
    (hc : ∃ x ∈ K, 0 < R x ∧ g x = R x) :
    ∃ s : Finset ι, Anchor K F R s ∧
      ∀ x c, (∀ i ∈ s, F i x ≤ c) → g x ≤ c := by
  obtain ⟨κ,_,G,a,hsub,hi,hpos,hone,he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  have hav : average G a = g := he
  have ha : a ∈ stdSimplex ℝ κ := ⟨fun j => (hpos j).le,hone⟩
  choose ρ hρ using fun j => hsub (Set.mem_range_self j)
  let s := Finset.univ.image ρ
  have hs (j : κ) : ρ j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hf (x) (hx : x ∈ K) (j : κ) : G j x ≤ R x := by
    rw [← hρ j]
    exact (hm x hx).1 _
  have hb (x) (c) (h : ∀ i ∈ s, F i x ≤ c) (j : κ) : G j x ≤ c := by
    rw [← hρ j]
    exact h _ (hs j)
  have hn : average G a ∈ DualFace K R := hav.symm ▸ hg
  have hle (x) (c) (h : ∀ i ∈ s, F i x ≤ c) : g x ≤ c := by
    rw [← hav]
    exact mean_le ha (hb x c h)
  refine ⟨s,⟨?_,?_,?_,?_⟩,hle⟩
  · intro i hi'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro x hx
    rw [hρ j]
    exact (mean_contact ha (hf x hx.1)
      (((hn x hx.1).2 hx.2).trans hx.2.symm) (hpos j)).trans hx.2
  · obtain ⟨x,hx,hp,he'⟩ := hc
    have he'' : average G a x = R x := by rw [hav,he']
    have hl := rows_independent hi hp (fun j => mean_contact ha (hf x hx) he'' (hpos j))
    exact rank_joint hl (fun j => ⟨ρ j,hs j,hρ j⟩)
      (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
  · intro i hi'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
    rw [hρ j]
    exact mean_signed ha hf hr hn (hpos j)
  intro x hx hu
  have h0 : average G a x = 0 := le_antisymm (mean_le ha (hb x 0 hu)) (hn x hx).1
  apply joint_iff.mpr
  intro i hi'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
  rw [hρ j]
  exact mean_contact ha (hb x 0 hu) h0 (hpos j)

end TangentChains.Deletion
