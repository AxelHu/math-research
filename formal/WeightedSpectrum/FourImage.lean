import WeightedSpectrum.FourSource
import WeightedSpectrum.FourExample
import WeightedSpectrum.AffineGrid

/-! The projected iid law satisfies the exact Borel equation used in
the stopping and covering argument. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open MeasureTheory Set
open Affine (streamLaw prependLetter)

variable (S : System) (p : Law)

def imageLaw : Measure ℝ :=
  (streamLaw (symbolLaw p)).map S.code

instance imageLaw_prob : IsProbabilityMeasure (S.imageLaw p) :=
  Measure.isProbabilityMeasure_map S.code_measurable.aemeasurable

theorem imageLaw_event {U : Set ℝ} (hU : MeasurableSet U) :
    (S.imageLaw p).real U = (streamLaw (symbolLaw p)).real (S.code ⁻¹' U) := by
  rw [measureReal_def, imageLaw, Measure.map_apply S.code_measurable hU, measureReal_def]

theorem imageLaw_supported :
    (S.imageLaw p).real (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [S.imageLaw_event p measurableSet_Icc.compl]
  have he : S.code ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ :=
    eq_empty_of_forall_notMem (fun z hz => hz (S.code_range z))
  rw [he, measureReal_empty]

theorem imageLaw_stationary :
    S.Stationary p (S.imageLaw p) := by
  refine ⟨S.imageLaw_supported p, ?_⟩
  intro U hU
  rw [S.imageLaw_event p hU, source_decompose (p:=p) (S.code_measurable hU),
    ← alphabet.sum_attach]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S.imageLaw_event p ((S.letter_continuous _).measurable hU)]
  congr 2
  ext z
  change S.code (prependLetter (e,z)) ∈ U ↔ S.letter e.val (S.code z) ∈ U
  rw [S.code_prepend]

end WeightedSpectrum.Four.System


namespace WeightedSpectrum.Four.Example
open MeasureTheory Filter
open Affine (streamLaw gridEntropy grid_renyi)

theorem grid_upper :
    limsup (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
      atTop ≤ 7/8 := by
  have hr : ∀ z, model.code z ∈ Set.Icc (0 : ℝ) 2 :=
    fun z => ⟨(model.code_range z).1, (model.code_range z).2.trans (by norm_num)⟩
  simp only [grid_renyi _ model.code_measurable hr]
  exact upper_bound (μ:=model.imageLaw law) (model.imageLaw_stationary law)

end WeightedSpectrum.Four.Example
