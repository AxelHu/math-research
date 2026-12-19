import MultiplicativeConvolutions.IndependentCalendarPosterior
import MultiplicativeConvolutions.RevealedClockDeterminesStop

/-! Realized calendars of the original process have nonzero one-letter
priors simultaneously. Their posterior is supported on precisely matching
letters, so the calendar stop is the original stop posterior-a.e. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarPosteriorSupport

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.FirstClockCut
open scoped Classical ENNReal
variable {J X L : Type*} [Countable J] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype X] [Fintype L]

omit [Countable J] in
theorem letter_fiber_full (μ : Measure X) [IsProbabilityMeasure μ] (g : X→L)
    (b : L) (h : (μ.map g) {b}≠0) :
    ∀ᵐ a ∂atomKernel μ g b,g a=b := by
  have hμ : μ (atomFiber g b)≠0 := by
    rw [Measure.map_apply (measurable_of_countable g) (measurableSet_singleton _)] at h
    exact h
  have hF : MeasurableSet (atomFiber g b) := (measurable_of_countable g) (measurableSet_singleton _)
  change ∀ᵐ a ∂atomConditional μ g b,g a=b
  rw [atomConditional,if_neg hμ]
  exact Measure.ae_smul_measure ((ae_restrict_iff' hF).mpr (Eventually.of_forall fun _ hx=>hx)) _

omit [MeasurableSingletonClass L] in
theorem priorLabels_ae_nonempty (μ : J→Measure X) [∀ j,IsProbabilityMeasure (μ j)] (g : J→X→L) :
    ∀ᵐ c ∂priorLabels μ g,∀ j,(μ j).map (g j) {c j}≠0 := by
  rw [ae_all_iff]
  intro j
  letI (i : J) : IsProbabilityMeasure ((μ i).map (g i)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  change ∀ᵐ c ∂Measure.infinitePi (fun i=>(μ i).map (g i)),(μ j).map (g j) {c j}≠0
  let ν := (μ j).map (g j)
  have hGood : ∀ᵐ b ∂ν,ν {b}≠0 := by
    apply ae_iff.mpr
    have e : {b | ¬ν {b}≠0} = ⋃ b : {b // ν {b}=0}, ({b.val} : Set L) := by
      ext b
      simp
    rw [e]
    exact measure_iUnion_null fun b=>b.prop
  exact (measurePreserving_eval_infinitePi (fun i=>(μ i).map (g i)) j).quasiMeasurePreserving.ae
    (p := fun b=>ν {b}≠0) hGood

theorem posterior_ae_all_calendar_coordinates (μ : J→Measure X) [∀ j,IsProbabilityMeasure (μ j)]
    (g : J→X→L) :
    ∀ᵐ c ∂priorLabels μ g,∀ᵐ x ∂productPosterior μ g c,∀ j,g j (x j)=c j := by
  filter_upwards [priorLabels_ae_nonempty μ g] with c hc
  rw [ae_all_iff]
  intro j
  change ∀ᵐ x ∂Measure.infinitePi (fun i=>atomKernel (μ i) (g i) (c i)),g j (x j)=c j
  exact (measurePreserving_eval_infinitePi (fun i=>atomKernel (μ i) (g i) (c i)) j).quasiMeasurePreserving.ae <|
    letter_fiber_full (μ j) (g j) (c j) (hc j)

omit [Countable J] in
theorem posterior_ae_realized_cuts {I : Type*} [Countable I]
    (μ : I→Measure X) [∀ i,IsProbabilityMeasure (μ i)]
    (g : I→X→L) (d : I→X→ℝ) (e : I→L→ℝ) (hde : ∀ i a,d i a=e i (g i a))
    {δ : ℝ} (hδ : 0<δ) (hd : ∀ i a,δ≤d i a) (he : ∀ i b,δ≤e i b) (t : I→ℝ) :
    let Q := priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    ∀ᵐ c ∂Q,∀ᵐ x ∂κ c,∀ i,
      firstCut (d i) hδ (hd i) (fun j=>x (i,j)) (t i)=
        firstCut (e i) hδ (he i) (fun j=>c (i,j)) (t i) := by
  intro Q κ
  filter_upwards [posterior_ae_all_calendar_coordinates (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)] with c hc
  filter_upwards [hc] with x hx
  intro i
  apply firstCut_eq_of_letterwise
  intro j
  rw [hde,hx (i,j)]

end MultiplicativeConvolutions.CalendarPosteriorSupport
