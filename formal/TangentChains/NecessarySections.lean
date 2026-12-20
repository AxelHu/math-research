import TangentChains.TestMaximum

/-! A finite maximum of m terms controls contacts in sections cut
out by strictly fewer than m homogeneous inequalities. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ} {m : ℕ}

omit [FiniteDimensional ℝ E] in
theorem lower_of_domination (hm : MaximumOn K (adjoin g fun i => g + L i) R)
    (hn : ∀ p ∈ K, 0 ≤ R p)
    (hd : ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ K, h p ≤ c * R p) : LowerBound K h L g := by
  obtain ⟨c,hc,hb⟩ := hd
  have hc' := add_pos_of_nonneg_of_pos hc one_pos
  refine ⟨(c+1)⁻¹,inv_pos.mpr hc',?_⟩
  intro p hp hh
  have ht : (c+1)⁻¹ ≤ R p := by
    rw [← mul_one (c+1)⁻¹,inv_mul_le_iff₀ hc']
    exact hh.symm.trans_le ((hb p hp).trans (mul_le_mul_of_nonneg_right (lt_add_one c).le (hn p hp)))
  obtain ⟨i,hi⟩ := (hm p hp).2
  rw [← hi] at ht
  cases i with
  | none => exact Or.inl ht
  | some i => exact Or.inr ⟨i,ht⟩

theorem surjection [Fintype ι] (hi : Fintype.card ι < m) :
    ∃ e : Fin m → Option ι, Function.Surjective e := by
  have hn : Fintype.card (Option ι) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  exact ⟨_,Function.invFun_surjective e.injective⟩

theorem bounded_of_domination (hc : ConeHyp K) (hd : DominationFor K (Fin m)) :
    BoundedSections K m := by
  intro h hh ι _ hi L g hg hn
  obtain ⟨e,he⟩ := surjection hi
  obtain ⟨R,hm⟩ := maximum_exists K (adjoin g fun i => g + L i)
  obtain ⟨hr,hf,_⟩ := test_maximum hc hh hg hn hm
  exact lower_of_domination hm hr (hd _ _ (maximum_surjection hm he) hr h hf)

theorem closed_of_stable (hc : ConeHyp K) (hs : StableFor K (Fin m)) :
    ClosedSections K m := by
  intro h hh ι _ hi L
  obtain ⟨e,he⟩ := surjection hi
  suffices closure (contacts K h L) ⊆ contacts K h L by
    rw [← Set.Subset.antisymm this subset_closure]
    exact isClosed_closure
  intro q hq
  by_contra hn
  let g := q.toLinearMap
  have hg : g ∈ DualFace K h := closure_face hq
  obtain ⟨R,hm⟩ := maximum_exists K (adjoin g fun i => g + L i)
  obtain ⟨hr,_⟩ := test_maximum hc hh hg (L := L) hn hm
  exact test_instability hc hh hg (L := L) hn hm hq (hs _ _ (maximum_surjection hm he) hr)

end TangentChains.Sections
