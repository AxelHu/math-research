import WeightedSpectrum.AffineSource

/-! The projected iid law satisfies the exact Borel equation used in
the stopping and covering argument. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open MeasureTheory Set

variable (S : System) (α : ℝ)

def imageLaw : Measure ℝ :=
  (streamLaw (S.symbolLaw α)).map S.code

instance imageLaw_prob [IsProbabilityMeasure (S.symbolLaw α)] : IsProbabilityMeasure (S.imageLaw α) :=
  Measure.isProbabilityMeasure_map S.code_measurable.aemeasurable

theorem imageLaw_event {U : Set ℝ} (hU : MeasurableSet U) :
    (S.imageLaw α).real U = (streamLaw (S.symbolLaw α)).real (S.code ⁻¹' U) := by
  rw [measureReal_def, imageLaw, Measure.map_apply S.code_measurable hU, measureReal_def]

theorem imageLaw_supported :
    (S.imageLaw α).real (Icc (0 : ℝ) 2)ᶜ = 0 := by
  rw [S.imageLaw_event α measurableSet_Icc.compl]
  have he : S.code ⁻¹' (Icc (0 : ℝ) 2)ᶜ = ∅ :=
    eq_empty_of_forall_notMem (fun z hz => hz (S.code_range z))
  rw [he, measureReal_empty]

theorem imageLaw_stationary [IsProbabilityMeasure (S.symbolLaw α)] (hα : 0 ≤ α) (hβ : α ≤ 1) :
    S.Stationary α (S.imageLaw α) := by
  refine ⟨S.imageLaw_supported α, ?_⟩
  intro U hU
  rw [S.imageLaw_event α hU, S.source_decompose hα hβ (S.code_measurable hU),
    ← S.alphabet.sum_attach]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S.imageLaw_event α ((S.letter_continuous _).measurable hU)]
  congr 2
  ext z
  change S.code (prependLetter (e,z)) ∈ U ↔ S.letter e.val (S.code z) ∈ U
  rw [S.code_prepend]

end WeightedSpectrum.Affine.System
