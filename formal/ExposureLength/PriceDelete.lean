import ExposureLength.PriceJoin

/-! The sharp deletion bound at each prescribed zero cone.
We quantify over all finite systems of internal cuts instead
of taking a numerical minimum over their cardinalities. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Module

variable [Fintype ι] [FiniteDimensional ℝ E] {R : E → ℝ}

def priced (K : Set E) (R : E → ℝ) (n : ℕ) :=
  ∀ {κ : Type*} [Fintype κ] (L : κ → E →ₗ[ℝ] ℝ), represents K R L →
    n + 2 * finrank ℝ (Submodule.span ℝ (zeros K R)) + 1 ≤
      finrank ℝ E + finrank ℝ (flatSpace K R) + Fintype.card κ

theorem anchored_delete (a : Anchor K F R S) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ S ⊆ s ∧ priced K R s.card := by
  obtain ⟨t,ht,hs,hact,hcov,hc⟩ := a.choose hk hm hr hh hu
  obtain ⟨b,_,he,hb⟩ := select_cuts hk hm hr
  obtain ⟨V,hV⟩ := join hm ht hact hcov he
  refine ⟨t ∪ b,V,hV,hs.trans Finset.subset_union_left,?_⟩
  intro κ _ L hL
  have hbc := hb L hL
  have ht' := Finset.card_union_le t b
  omega

theorem domination_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ priced K R s.card ∧
      ∀ f ∈ DualFace K R, UnboundedRatio K R f →
        f ∈ DualFace K V ∧ UnboundedRatio K V f := by
  obtain ⟨s,V,hV,_,hc⟩ := anchored_delete (empty_anchor K F R) hk hm hr hh hu
  exact ⟨s,V,hV,hc,fun _ hf hu' => ⟨hV.face_eq.symm ▸ hf,hV.preserve hu'⟩⟩

theorem general_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧
      ∀ {κ : Type*} [Fintype κ] (L : κ → E →ₗ[ℝ] ℝ), represents K R L →
        s.card ≤ max 1 (finrank ℝ E + finrank ℝ (flatSpace K R) -
          2 * finrank ℝ (Submodule.span ℝ (zeros K R))) + Fintype.card κ := by
  obtain ⟨t,ht,hact,hcov,hc⟩ := plain_active hk hm hr
  obtain ⟨b,_,he,hb⟩ := select_cuts hk hm hr
  obtain ⟨V,hV⟩ := join hm ht hact hcov he
  refine ⟨t ∪ b,V,hV,?_⟩
  intro κ _ L hL
  exact (Finset.card_union_le t b).trans (Nat.add_le_add hc (hb L hL))

end TangentChains.Deletion
