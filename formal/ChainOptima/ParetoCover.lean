import ChainOptima.ParetoSets

/-! Every configuration is dominated by one of a fixed finite set of
Pareto-optimal configurations. All zero-weight points are removed. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {W : ι → α → ℝ} {P : Set (Finset α)} {n : ℕ}

def trim (W : ι → α → ℝ) (T : Finset α) := T.filter fun x => ∃ i, 0 < W i x

theorem trim_sums (h0 : ∀ i x, 0 ≤ W i x) (T : Finset α) :
    costs W (trim W T) = costs W T := by
  funext i
  apply congrArg Neg.neg
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro x hx hn
  exact le_antisymm (le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hx,i,h⟩))) (h0 i x)

theorem pareto_cover [Finite ι] (hW : ∀ i, FiniteUpper (W i)) (h0 : ∀ i x, 0 ≤ W i x)
    (hn : ∀ T ∈ P, T.card ≤ n)
    (hd : ∀ T ∈ P, ∀ U ⊆ T, U ∈ P) :
    ∃ F : Finset (Finset α), (∀ T ∈ F, T ∈ P ∧ Active W T ∧ costs W T ∈ frontier W P) ∧
      ∀ U ∈ P, ∃ T ∈ F, ∀ i, (∑ x ∈ U, W i x) ≤ ∑ x ∈ T, W i x := by
  let H := pareto_sets_finite hW h0 hn
  refine ⟨H.toFinset,fun _ ht => H.mem_toFinset.mp ht,?_⟩
  intro U hU
  obtain ⟨v,hv,hm⟩ := (costs_pwo hW h0 hn).exists_le_minimal (Set.mem_image_of_mem _ hU)
  obtain ⟨T,hT,rfl⟩ := hm.1
  have he := trim_sums h0 T
  refine ⟨trim W T,H.mem_toFinset.mpr ⟨hd T hT _ (Finset.filter_subset _ _),
    fun _ hx => (Finset.mem_filter.mp hx).2,?_⟩,?_⟩
  · rw [he]
    exact hm
  have hl : costs W (trim W T) ≤ costs W U := he.trans_le hv
  exact fun i => neg_le_neg_iff.mp (hl i)

/-- All support points of scalar realizations of a fixed total lie in
a single finite set. Zero-weight points of a realization are ignored. -/
theorem FiniteUpper.possible_points {w : α → ℝ} (hw : FiniteUpper w)
    (h0 : ∀ x, 0 ≤ w x) (n : ℕ) (a : ℝ) :
    {x | ∃ T : Finset α, T.card ≤ n ∧ (∑ y ∈ T, w y) = a ∧ x ∈ T ∧ 0 < w x}.Finite := by
  have hf := (hw.fiber h0 n a).biUnion (fun T _ => T.finite_toSet)
  refine hf.subset ?_
  rintro x ⟨T,hT,he,hx,hp⟩
  refine Set.mem_iUnion₂.mpr ⟨positiveCore w T,⟨?_,?_,?_⟩,Finset.mem_filter.mpr ⟨hx,hp⟩⟩
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hT
  · exact fun _ hy => (Finset.mem_filter.mp hy).2
  exact (positiveCore_sum h0 T).trans he

end ChainOptima
