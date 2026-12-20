import ChainOptima.Obstruction.FourBasis

/-! The sharp separations use the full nonnegative part of the
indicated real spans, with gaps at every member including zero. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open SharpChain SharpChain.Sample MeasureTheory Node

theorem full_optimum (μ : Measure Node) [IsFiniteMeasure μ] (hm : InAtomSpan full μ) :
    (∃ e, DistanceGap μ e) ∧ BestChain μ (branch 0) := by
  obtain ⟨_,_,_,_,h⟩ := (full_iff μ).mp hm
  exact ⟨h.gap,h.winner⟩

theorem slice_optimum (μ : Measure Node) [IsFiniteMeasure μ] (hm : InAtomSpan slice μ) :
    (∃ e, DistanceGap μ e) ∧ BestChain μ (branch 0) ∧
      ∀ T, BestChain μ T →
        positiveCore (atom μ) T = positiveCore (atom μ) (branch 0) := by
  obtain ⟨_,_,_,h⟩ := (slice_iff μ).mp hm
  exact ⟨h.gap,h.winner,fun _ => h.unique_core⟩

theorem full_unbounded (N : ℕ) :
    ∃ μ : Measure Node, IsFiniteMeasure μ ∧ InAtomSpan full μ ∧
      ∃ T, BestChain μ T ∧ N < (positiveCore (atom μ) T).card :=
  ⟨tie N,inferInstance,(full_iff _).mpr ⟨_,_,_,_,tie_models N⟩,
    branch (N+1),tie_best N,tie_card N⟩

theorem slice_failure {L : ℝ} (hl : 1 < L) (F : Finset Node) :
    ∃ μ : Measure Node, IsFiniteMeasure μ ∧ InAtomSpan slice μ ∧ ¬ Margin F L μ := by
  obtain ⟨n,hn⟩ := no_margin hl F
  exact ⟨side n,inferInstance,(slice_iff _).mpr ⟨_,_,_,side_models n⟩,hn⟩

end ChainOptima.Obstruction.Four
