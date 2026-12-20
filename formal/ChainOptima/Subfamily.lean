import ChainOptima.Joint

/-! The objectives can also be optimized on any subclass, even one
which is not closed under deletion. Reduce its hereditary closure then
extend each retained feasible set by a fixed representative. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {P Q : Set (Finset α)} {F : Finset α}
    {W : ι → α → ℝ} {f : α → ℝ} {L : ℝ}

def hereditaryClosure (Q : Set (Finset α)) : Set (Finset α) :=
  {U | ∃ T ∈ Q, U ⊆ T}

theorem subset_closure (Q : Set (Finset α)) : Q ⊆ hereditaryClosure Q :=
  fun T ht => ⟨T,ht,Finset.Subset.refl _⟩

theorem Controlled.mono (h : Controlled P f) (hs : Q ⊆ P) : Controlled Q f := by
  refine ⟨h.small,?_⟩
  intro b hb
  obtain ⟨G,hG⟩ := h.tail b hb
  exact ⟨G,fun T ht => hG T (hs ht)⟩

theorem System.closure_subset (h : System P) (hs : Q ⊆ P) : hereditaryClosure Q ⊆ P := by
  rintro _ ⟨T,ht,hu⟩
  exact h.down (hs ht) hu

theorem System.closure (h : System P) (hs : Q ⊆ P) (hne : Q.Nonempty) :
    System (hereditaryClosure Q) := by
  obtain ⟨T,ht⟩ := hne
  refine ⟨⟨T,ht,Finset.empty_subset _⟩,?_,?_⟩
  · rintro U V ⟨S,hS,hu⟩ hv
    exact ⟨S,hS,hv.trans hu⟩
  exact h.wf.mono (fun _ _ h' => ⟨h.closure_subset hs h'.1,h'.2⟩)

theorem JointReduction.extend (h : JointReduction (hereditaryClosure Q) F W L)
    (h0 : ∀ i x, 0 ≤ W i x) (hL : 1 ≤ L) : ∃ G, JointReduction Q G W L := by
  have ht (U : Finset α) : ∃ T, U ∈ hereditaryClosure Q → T ∈ Q ∧ U ⊆ T := by
    by_cases hh : U ∈ hereditaryClosure Q
    · obtain ⟨T,hT,hu⟩ := hh
      exact ⟨T,fun _ => ⟨hT,hu⟩⟩
    exact ⟨∅,fun hv => (hh hv).elim⟩
  choose R hR using ht
  let G := F ∪ F.powerset.biUnion R
  refine ⟨G,?_⟩
  intro T hT
  obtain ⟨U,hU,hu,he⟩ := h T (subset_closure Q hT)
  obtain ⟨hQ,hsub⟩ := hR U hU
  have hh : R U ⊆ G := (Finset.subset_biUnion_of_mem R
    (Finset.mem_powerset.mpr hu)).trans Finset.subset_union_right
  refine ⟨R U,hQ,hh,?_⟩
  intro i
  have hf : F ⊆ G := Finset.subset_union_left
  exact ((Finset.sum_le_sum (fun x _ => boost_anti hL (h0 i) hf x)).trans (he i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => h0 i x))

theorem joint_subfamily [Finite ι] (h : System P) (hs : Q ⊆ P)
    (hW : ∀ i, Controlled P (W i)) (h0 : ∀ i x, 0 ≤ W i x) (hL : 1 ≤ L) :
    ∃ F, JointReduction Q F W L := by
  rcases Set.eq_empty_or_nonempty Q with hq|hq
  · subst Q
    exact ⟨∅,fun _ ht => (Set.notMem_empty _ ht).elim⟩
  obtain ⟨F,hF⟩ := joint_reduction (h.closure hs hq)
    (fun i => (hW i).mono (h.closure_subset hs)) h0 hL
  exact hF.extend h0 hL

end ChainOptima
