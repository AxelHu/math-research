import CommonStates.Branches
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# An ergodic dichotomy for pairs of observations

The region carrying the absolutely continuous part is forward
invariant modulo null sets. No invertibility of the evolution or
injectivity of the observations is needed.
-/

open MeasureTheory Set Filter

noncomputable section

namespace CommonStates.Joint

universe u v w z

variable {X : Type u} {Y : Type v} {Ω : Type w} {ι : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

theorem ac_region (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    ∃ A : Set Ω, MeasurableSet A ∧ q Aᶜ = 0 ∧ p.restrict A ≪ q := by
  obtain ⟨A, hA, hs, hq⟩ := Measure.mutuallySingular_singularPart p q
  refine ⟨A, hA, hq, Measure.AbsolutelyContinuous.mk ?_⟩
  intro U hU hu
  rw [Measure.restrict_apply hU, ← Measure.singularPart_add_rnDeriv p q, Measure.add_apply]
  rw [measure_mono_null inter_subset_right hs,
    measure_mono_null inter_subset_left ((withDensity_absolutelyContinuous q (p.rnDeriv q)) hu)]
  exact zero_add _

variable {Z : Ω → X × Y} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

theorem dichotomy [Countable ι] (hT : Ergodic T μ) (hZ : Measurable Z)
    (b : Branches Z (Z ∘ T) ι) :
    let p := μ.map Z
    p ⟂ₘ p.fst.prod p.snd ∨ p ≪ p.fst.prod p.snd := by
  let p := μ.map Z
  let q := p.fst.prod p.snd
  have hm := hT.toMeasurePreserving
  have ht : μ.map (Z ∘ T) = p := by rw [← Measure.map_map hZ hm.measurable, hm.map_eq]
  obtain ⟨A, hA, hq, hreg⟩ := ac_region p q
  let U := Z ⁻¹' A
  let r := μ.restrict U
  have hr : r.map Z ≪ q := by
    rw [← Measure.restrict_map hZ hA]
    exact hreg
  have hnext : r.map (Z ∘ T) ≪ q := by
    have h' := branches hZ (hZ.comp hm.measurable) b
      (show r ≪ μ from Measure.absolutelyContinuous_restrict) hr
    rw [ht] at h'
    exact h'
  have hinc : U ≤ᵐ[μ] T ⁻¹' U := by
    have hz := hnext hq
    rw [Measure.map_apply (hZ.comp hm.measurable) hA.compl,
      Measure.restrict_apply (hZ.comp hm.measurable hA.compl), inter_comm] at hz
    exact ae_le_set.mpr hz
  rcases hT.ae_empty_or_univ_of_ae_le_preimage (hZ hA).nullMeasurableSet hinc with h | h
  · left
    refine ⟨A, hA, ?_, hq⟩
    rw [Measure.map_apply hZ hA]
    exact ae_eq_empty.mp h
  · right
    have hfull : A =ᵐ[p] Set.univ := by
      apply ae_eq_univ.mpr
      rw [Measure.map_apply hZ hA.compl]
      exact ae_eq_univ.mp h
    rw [Measure.restrict_congr_set hfull, Measure.restrict_univ] at hreg
    exact hreg

end CommonStates.Joint
