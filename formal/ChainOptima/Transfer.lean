import ChainOptima.AtomSpan

/-! Translate finite weight optimization to chain distance, retaining both
the off-set mass bound and the comparison with the trace. -/

noncomputable section
namespace ChainOptima

open SharpChain MeasureTheory SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    {μ : Measure α} [IsFiniteMeasure μ] {F T U : Finset α} {L : ℝ}

theorem Wins.best (h : Wins F L (atom μ) T) (hL : 1 ≤ L) : BestChain μ T := by
  refine ⟨h.2.1,le_antisymm (le_csInf (outside_nonempty _) ?_) (distance_le μ T h.2.1)⟩
  rintro _ ⟨U,hu,rfl⟩
  rw [outside_atoms,outside_atoms]
  exact sub_le_sub_left (h.upper hL (atom_nonneg μ) hu) _

theorem Wins.measure_gap (h : Wins F L (atom μ) T) (hL : 1 < L) :
    ∃ e, DistanceGap μ e := by
  have hb := h.best hL.le
  obtain ⟨e,he,hh⟩ := h.gap hL (atom_nonneg μ)
  refine ⟨e,he,⟨T,hb⟩,?_⟩
  intro U hu hx
  rw [← hb.2,outside_atoms,outside_atoms] at hx
  have ht := hh U hu (by linarith only [hx])
  exact ⟨hu,by rw [← hb.2,outside_atoms,outside_atoms,ht]⟩

theorem Wins.margin (h : Wins F L (atom μ) T) (hL : 1 ≤ L) (hu : LinearSet U) :
    chainDistance μ + (L-1) * μ.real ((U \ F : Finset α) : Set α) ≤ μ.real (U : Set α)ᶜ := by
  rw [← (h.best hL).2,outside_atoms,outside_atoms,← sum_measureReal_singleton (U \ F)]
  have he := h.2.2 U hu
  unfold atom at he ⊢
  linarith only [he]

theorem Wins.trace (h : Wins F L (atom μ) T) (hL : 1 ≤ L) (hu : LinearSet U) :
    (L-1) * (μ.real ((U ∩ F : Finset α) : Set α)ᶜ - chainDistance μ) ≤
      L * (μ.real (U : Set α)ᶜ - chainDistance μ) := by
  rw [← (h.best hL).2,outside_atoms,outside_atoms,outside_atoms]
  linarith only [trace_compare (h.2.2 U hu)]

theorem Captures.support (h : Captures F L (atom μ)) (hL : 1 < L) (hu : BestChain μ U) :
    positiveCore (atom μ) U ⊆ F := by
  apply h.optimal_support hL (atom_nonneg μ) hu.1
  intro T ht
  have hb := hu.compare T ht
  rw [outside_atoms,outside_atoms] at hb
  linarith only [hb]

theorem chain_finite_distance_gap (μ : Measure α) [IsFiniteMeasure μ]
    (h : ChainFiniteOn (atoms μ)) : ∃ e, DistanceGap μ e := by
  obtain ⟨F,hc⟩ := capture_single μ h (L := 2) one_le_two
  obtain ⟨T,ht⟩ := hc.maximize
  exact Wins.measure_gap (T := T) ht one_lt_two

end ChainOptima
