import ExposureLength.PairPreserve

/-! A finite homogeneous halfspace description rules out drift,
and gives domination for every finite maximum. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


def polyhedral (K : Set E) : Prop :=
  ∃ A : Finset (E →ₗ[ℝ] ℝ), ∀ x, x ∈ K ↔ ∀ u ∈ A, 0 ≤ u x

theorem poly_product (hk : polyhedral K) (hl : polyhedral L) : polyhedral (K ×ˢ L) := by
  obtain ⟨A,hA⟩ := hk
  obtain ⟨B,hB⟩ := hl
  refine ⟨A.image (first V) ∪ B.image (second E),fun z => ⟨?_,?_⟩⟩
  · intro hz f hf
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact (hA _).mp hz.1 _ hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact (hB _).mp hz.2 _ hv
  intro h
  exact ⟨(hA _).mpr fun u hu => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)),
    (hB _).mpr fun v hv => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩

variable [FiniteDimensional ℝ E]

theorem poly_margin [Finite ι] (hk : polyhedral K) {G : ι → E →ₗ[ℝ] ℝ}
    (hcov : PositiveCover K G u) : Margin K G u := by
  obtain ⟨A,hA⟩ := hk
  let H : ι ⊕ A → E →ₗ[ℝ] ℝ := Sum.elim G (fun f => -f.val)
  have hfull (x : E) (hp : 0 < u x) : ∃ j, 0 < H j x := by
    by_cases hx : x ∈ K
    · obtain ⟨i,hi⟩ := hcov x hx hp
      exact ⟨Sum.inl i,hi⟩
    rw [hA] at hx
    push Not at hx
    obtain ⟨f,hf,hn⟩ := hx
    exact ⟨Sum.inr ⟨f,hf⟩,neg_pos.mpr hn⟩
  obtain ⟨c,hc,hh⟩ := margin_of_halfspace hfull K
  refine ⟨c,hc,?_⟩
  intro x hx hp
  obtain ⟨i|f,he⟩ := hh x hx hp
  · exact ⟨i,he⟩
  have hn : H (Sum.inr f) x ≤ 0 := neg_nonpos.mpr ((hA _).mp hx _ f.property)
  exact False.elim (hp.not_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos hc.le hn)))

theorem poly_domination [Finite ι] (hk : polyhedral K) : DominationFor K ι := by
  intro G T hm hr h hh
  exact (poly_margin hk (hm.cover hr hh)).dominates hm hr

theorem poly_no_drift (hk : polyhedral K) : ¬drift K := by
  rintro ⟨a,ha,b,hb,hr⟩
  let G := fun _ : Unit => a
  have hcov : PositiveCover K G b := by
    intro x hx hp
    exact ⟨(),(ha x hx).lt_of_ne fun he => hp.not_ge (hb _ hx he.symm)⟩
  have hm : MaximumOn K G a := fun _ _ => ⟨fun _ => le_rfl,(),rfl⟩
  obtain ⟨c,hc,hh⟩ := (poly_margin hk hcov).dominates hm ha
  obtain ⟨x,hx,he⟩ := hr c hc
  exact he.not_ge (hh x hx)

end TangentChains.Pair
