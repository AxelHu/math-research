import ChainOptima.Complete

/-! Exact criteria for finite attainment, positive separation and
finite determination for an individual law. The ambient order and
the positive support may have infinite chains. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {μ : Measure α} [IsFiniteMeasure μ] {C : Set α} {L : ℝ}

omit [MeasurableSingletonClass α] [IsFiniteMeasure μ] in
theorem CompleteChain.best (h : CompleteChain μ C) (hc : C.Finite) :
    BestChain μ hc.toFinset := by
  refine ⟨fun _ _ hx hy => h.linear.total (hc.mem_toFinset.mp hx) (hc.mem_toFinset.mp hy),?_⟩
  rw [hc.coe_toFinset]
  exact h.optimal

theorem finite_attainment (μ : Measure α) [IsFiniteMeasure μ] :
    (∃ T, BestChain μ T) ↔ ∃ C, CompleteChain μ C ∧ C.Finite := by
  constructor
  · rintro ⟨T,ht⟩
    let U := positiveCore (atom μ) T
    have hu : LinearSet U := (positiveCore_mem ht.1).1
    refine ⟨(U : Set α),⟨fun _ hx => (Finset.mem_filter.mp hx).2,
      fun _ hx _ hy _ => hu hx hy,?_⟩,U.finite_toSet⟩
    unfold U
    rw [← ht.2,outside_atoms,outside_atoms,positiveCore_sum (atom_nonneg μ)]
  rintro ⟨C,hc,hf⟩
  exact ⟨_,hc.best hf⟩

theorem gap_criterion (μ : Measure α) [IsFiniteMeasure μ] :
    (∃ e, DistanceGap μ e) ↔ AllFinite μ := by
  constructor
  · rintro ⟨e,he⟩ C hc
    have hl := hc.optimal.trans_lt (lt_add_of_pos_right _ he.pos)
    obtain ⟨T,ht,hh⟩ := countable_approximation μ ((atoms_countable μ).mono hc.pos) hl
    have hb := he.gap T (fun _ _ hx hy => hc.linear.total (ht hx) (ht hy)) hh
    refine T.finite_toSet.subset ?_
    intro x hx
    have hi : (↑(insert x T) : Set α) ⊆ C := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx ht
    have hu : LinearSet (insert x T) := fun _ _ hy hz => hc.linear.total (hi hy) (hi hz)
    exact (hb.extension hu (Finset.subset_insert _ _)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hc.pos hx⟩)
  intro h
  obtain ⟨C,hc⟩ := complete_exists μ
  obtain ⟨_,e,he,hh⟩ := h.near
  exact ⟨e,he,⟨_,hc.best (h C hc)⟩,fun T ht hx => (hh T ht hx).1⟩

theorem AllFinite.cores (h : AllFinite μ) :
    {V | ∃ T, BestChain μ T ∧ V = positiveCore (atom μ) T}.Finite := by
  obtain ⟨F,_,he,hh⟩ := h.near
  refine F.powerset.finite_toSet.subset ?_
  rintro _ ⟨T,ht,rfl⟩
  exact Finset.mem_powerset.mpr (hh T ht.1 (ht.2.trans_lt (lt_add_of_pos_right _ he))).2

theorem AllFinite.capture (h : AllFinite μ) (hL : 1 < L) :
    ∃ F, Captures F L (atom μ) := by
  obtain ⟨C,hc⟩ := complete_exists μ
  obtain ⟨E,e,he,hh⟩ := h.near
  have hp := sub_pos.mpr hL
  obtain ⟨G,hG⟩ := (controlled_measure Set.univ μ).tail _ (div_pos he hp)
  let T := (h C hc).toFinset
  have ht : BestChain μ T := hc.best _
  let F := T ∪ (E ∪ G)
  have hg : G ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  have hf : E ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  refine ⟨F,?_⟩
  intro U hu
  refine ⟨T,Finset.subset_union_left,ht.1,?_⟩
  rcases lt_or_ge (μ.real (U : Set α)ᶜ) (chainDistance μ + e) with hx|hx
  · obtain ⟨hb,hs⟩ := hh U hu hx
    have hz : (∑ x ∈ U \ F, atom μ x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      exact le_antisymm (le_of_not_gt fun hp =>
        hn (hf (hs (Finset.mem_filter.mpr ⟨hx,hp⟩)))) (atom_nonneg _ _)
    have heq := hb.2.trans ht.2.symm
    rw [outside_atoms,outside_atoms] at heq
    rw [hz,mul_zero,add_zero]
    linarith only [heq]
  have hb := hG (U \ F) (Set.mem_univ _) (Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (hg hy)))
  simp only [abs_of_nonneg (atom_nonneg μ _)] at hb
  rw [← ht.2,outside_atoms,outside_atoms] at hx
  linarith only [hx,(le_div_iff₀' hp).mp hb]

theorem capture_criterion (μ : Measure α) [IsFiniteMeasure μ] (hL : 1 < L) :
    (∃ F, Captures F L (atom μ)) ↔ AllFinite μ := by
  refine ⟨?_,fun h => h.capture hL⟩
  rintro ⟨F,hF⟩
  obtain ⟨T,ht⟩ := hF.maximize
  exact (gap_criterion μ).mp (Wins.measure_gap (T := T) ht hL)

end ChainOptima
