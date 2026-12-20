import ChainOptima.Criterion

/-! Recast a finite reduction as linear inequalities in each competing
finite chain. This formulation is convenient for interpolation. -/

noncomputable section
namespace ChainOptima

open MeasureTheory SharpChain SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ : Measure α} [IsFiniteMeasure μ]
    {F G : Finset α} {L : ℝ}

def Margin (F : Finset α) (L : ℝ) (μ : Measure α) : Prop :=
  ∀ T : Finset α, LinearSet T →
    chainDistance μ + (L-1) * μ.real ((T \ F : Finset α) : Set α) ≤ μ.real (T : Set α)ᶜ

theorem Margin.enlarge (h : Margin F L μ) (hL : 1 ≤ L) (hs : F ⊆ G) : Margin G L μ := by
  intro T ht
  have he : (T \ G : Finset α) ⊆ T \ F := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hs
  have hh := measureReal_mono (μ := μ) (Finset.coe_subset.mpr he)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hL))).trans (h T ht)

variable [MeasurableSingletonClass α]

theorem Captures.margin (h : Captures F L (atom μ)) (hL : 1 ≤ L) : Margin F L μ := by
  obtain ⟨T,ht⟩ := h.maximize
  exact fun _ hu => Wins.margin (T := T) ht hL hu

theorem Margin.support (h : Margin F L μ) (hL : 1 < L) {C : Set α}
    (hc : CompleteChain μ C) : C ⊆ F := by
  intro x hx
  by_contra hn
  have hp : 0 < (L-1) * atom μ x := mul_pos (sub_pos.mpr hL) (hc.pos hx)
  obtain ⟨T,ht,he⟩ := countable_approximation μ ((atoms_countable μ).mono hc.pos)
    (hc.optimal.trans_lt (lt_add_of_pos_right _ hp))
  have hi : (↑(insert x T) : Set α) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hx ht
  have hu : LinearSet (insert x T) := fun _ _ hy hz => hc.linear.total (hi hy) (hi hz)
  have hb : atom μ x ≤ μ.real ((insert x T \ F : Finset α) : Set α) :=
    measureReal_mono (Set.singleton_subset_iff.mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hn⟩))
  have hh := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr hL.le))).trans (h _ hu)
  have hs : (T : Set α) ⊆ (↑(insert x T) : Set α) := Finset.coe_subset.mpr (Finset.subset_insert _ _)
  exact he.not_ge (hh.trans (measureReal_mono (Set.compl_subset_compl.mpr hs)))

theorem Margin.all_finite (h : Margin F L μ) (hL : 1 < L) : AllFinite μ :=
  fun _ hc => F.finite_toSet.subset (h.support hL hc)

theorem Margin.captures (h : Margin F L μ) (hL : 1 < L) : Captures F L (atom μ) := by
  obtain ⟨C,hc⟩ := complete_exists μ
  let H := h.all_finite hL C hc
  have ht := hc.best H
  intro U hu
  refine ⟨H.toFinset,fun _ hx => h.support hL hc (H.mem_toFinset.mp hx),ht.1,?_⟩
  have hh := h U hu
  rw [← ht.2,outside_atoms,outside_atoms,← sum_measureReal_singleton (U \ F)] at hh
  unfold atom at hh ⊢
  linarith only [hh]

theorem margin_iff (μ : Measure α) [IsFiniteMeasure μ] (hL : 1 < L) :
    (∃ F, Margin F L μ) ↔ AllFinite μ := by
  constructor
  · rintro ⟨F,hF⟩
    exact hF.all_finite hL
  intro h
  obtain ⟨F,hF⟩ := h.capture hL
  exact ⟨F,hF.margin hL.le⟩

end ChainOptima
