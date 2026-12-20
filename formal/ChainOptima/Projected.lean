import ChainOptima.JointFrontier

/-! Projection through deletion of common zero points preserves the
simultaneous bounds. Representatives in the original subclass are
chosen before the coefficients. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {W : ι → α → ℝ} {Q P : Set (Finset α)} {L : ℝ}

theorem restore_trim {F : Finset α} (h0 : ∀ i x, 0 ≤ W i x)
    (h : JointReduction (trim W '' Q) F W L) (hL : 1 ≤ L) :
    ∃ G, JointReduction Q G W L := by
  have ht (U : Finset α) : ∃ T, U ∈ trim W '' Q → T ∈ Q ∧ trim W T = U := by
    by_cases hh : U ∈ trim W '' Q
    · obtain ⟨T,hT,hu⟩ := hh
      exact ⟨T,fun _ => ⟨hT,hu⟩⟩
    exact ⟨∅,fun hv => (hh hv).elim⟩
  choose R hR using ht
  let G := F ∪ F.powerset.biUnion R
  refine ⟨G,?_⟩
  intro T hT
  obtain ⟨U,hU,hu,he⟩ := h _ (Set.mem_image_of_mem _ hT)
  obtain ⟨hQ,hsub⟩ := hR U hU
  have hh : R U ⊆ G := (Finset.subset_biUnion_of_mem R
    (Finset.mem_powerset.mpr hu)).trans Finset.subset_union_right
  refine ⟨R U,hQ,hh,?_⟩
  intro i
  have hf : F ⊆ G := Finset.subset_union_left
  have hm : (∑ x ∈ trim W T, boost G L (W i) x) = ∑ x ∈ T, boost G L (W i) x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x hx hn
    have hz : W i x = 0 := le_antisymm (le_of_not_gt fun hp =>
      hn (Finset.mem_filter.mpr ⟨hx,i,hp⟩)) (h0 i x)
    simp [boost,hz]
  have hv : U ⊆ R U := by
    conv_lhs => rw [← hsub]
    exact Finset.filter_subset _ _
  rw [← hm]
  exact ((Finset.sum_le_sum (fun x _ => boost_anti hL (h0 i) hf x)).trans (he i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hv (fun x _ _ => h0 i x))

theorem joint_projected [Finite ι] (h : System P) (hs : trim W '' Q ⊆ P)
    (hW : ∀ i, Controlled P (W i)) (h0 : ∀ i x, 0 ≤ W i x) (hL : 1 ≤ L) :
    ∃ F, JointReduction Q F W L := by
  obtain ⟨F,hF⟩ := joint_subfamily h hs hW h0 hL
  exact restore_trim h0 hF hL

end ChainOptima
