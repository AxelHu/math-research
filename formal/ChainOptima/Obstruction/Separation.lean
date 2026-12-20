import ChainOptima.Obstruction.Realize
import ChainOptima.Criterion

/-! Every nonnegative law in the three-dimensional span has a
strict positive gap over its nonoptimal finite chains. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped Classical

variable {μ : Measure Node} [IsFiniteMeasure μ] {a b c : ℝ}

theorem Realizes.all_finite (h : Realizes μ a b c) : AllFinite μ := by
  intro C hc
  by_cases ht : ∃ i, test i ∈ C
  · obtain ⟨i,hi⟩ := ht
    exact (Set.finite_singleton (test i)).subset fun _ hx =>
      test_only (hc.linear.total hx hi)
  by_cases hl : ∃ i, leaf i ∈ C
  · obtain ⟨i,hi⟩ := hl
    exact (branch i).finite_toSet.subset fun _ hx => leaf_branch (hc.linear.total hx hi)
  rcases h.legal.leaf_nonneg.eq_or_lt with hz|hz
  · have hb := h.legal.spine_zero hz.symm
    apply (Set.finite_singleton root).subset
    intro x hx
    have hp : 0 < atom μ x := hc.pos hx
    rw [h x] at hp
    cases x with
    | root => exact Set.mem_singleton _
    | spine i => simp [weight,hb] at hp
    | leaf i => exact (hl ⟨i,hx⟩).elim
    | test i => exact (ht ⟨i,hx⟩).elim
  obtain ⟨n,hn⟩ := h.legal.beat_spine hz
  have hd := distance_le μ _ (branch_linear n)
  rw [measureReal_compl (branch n).measurableSet,h.on_branch] at hd
  have hb : μ.real Cᶜ < μ.real Set.univ - (a+b) := by
    linarith only [hd,hn,hc.optimal]
  obtain ⟨T,hT,hlt⟩ := countable_approximation μ (Set.to_countable C) hb
  have hi := prefix_bound T (fun i hx => ht ⟨i,hT hx⟩) (fun i hx => hl ⟨i,hT hx⟩)
  have hm := measureReal_mono (μ := μ) (Finset.coe_subset.mpr hi)
  rw [measureReal_compl T.measurableSet] at hlt
  linarith only [hm,hlt,h.prefix_upper (T.sup depth)]

theorem Realizes.gap (h : Realizes μ a b c) : ∃ e, DistanceGap μ e :=
  (gap_criterion μ).mpr h.all_finite

end ChainOptima.Obstruction
