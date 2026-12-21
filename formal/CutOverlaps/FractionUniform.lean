import CutOverlaps.FractionTail

/-! One common large event controls every atom and every
future conditioning level. -/

noncomputable section
open Set MeasureTheory Filter
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Cells Ω} {δ ε : ℝ}

theorem stable_chance (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Cells Ω)
    (inc : ∀ i j : ℕ, i ≤ j → (Y j).refines (Y i)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ ε ∧
      ∀ x ∈ G, ∀ j ≥ n, chance μ X (Y j) x ≤ chance μ X (Y n) x + δ := by
  let c := (X.parts.card:ℝ)+1
  have pc : 0 < c := by unfold c; positivity
  have good : ∀ᶠ n in atTop, ∀ U ∈ X.parts, μ.real (excursions μ Y U δ n) ≤ ε/c :=
    (eventually_all_finset _).mpr fun U hU =>
      excursion_small μ inc (X.part_meas hU) hd (div_pos he pc)
  filter_upwards [good] with n small
  let B := ⋃ U ∈ X.parts, excursions μ Y U δ n
  have meas : MeasurableSet B := by
    refine X.parts.measurableSet_biUnion fun U _ => MeasurableSet.iUnion fun k => ?_
    exact (rising_event inc _ _).measurable
  have cost : μ.real B ≤ ε := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum small).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc]
    exact (div_le_iff₀ pc).mpr (by unfold c; linarith only [he])
  refine ⟨Bᶜ,meas.compl,by rwa [compl_compl],?_⟩
  intro x hx j le
  by_contra! hit
  have inParts : X.atPoint x ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self x)
  exact hx (mem_iUnion₂.mpr ⟨_,inParts,mem_iUnion.mpr ⟨j,⟨j,le,by omega,hit⟩⟩⟩)

end CutOverlaps.Cells
