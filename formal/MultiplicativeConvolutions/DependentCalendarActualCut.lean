import MultiplicativeConvolutions.DependentStoppedCalendarLaw
import MultiplicativeConvolutions.ActualRenewalState

/-! Exact calendar/clock compatibility on the original dependent path
space: all coordinate labels and all actual cuts, simultaneously. -/
noncomputable section
namespace MultiplicativeConvolutions.DependentCalendarActualCut
open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.CalendarPosteriorSupport
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open scoped Classical ENNReal
variable {J : Type*} [Countable J] {X L : J→Type*}
  [∀ j,MeasurableSpace (X j)] [∀ j,MeasurableSingletonClass (X j)] [∀ j,Fintype (X j)]
  [∀ j,MeasurableSpace (L j)] [∀ j,MeasurableSingletonClass (L j)] [∀ j,Fintype (L j)]

omit [∀ j,MeasurableSingletonClass (L j)] in
theorem prior_ae_label_positive (μ : ∀ j,Measure (X j)) [∀ j,IsProbabilityMeasure (μ j)]
    (g : ∀ j,X j→L j) :
    ∀ᵐ c ∂priorLabels μ g,∀ j,(μ j).map (g j) {c j}≠0 := by
  rw [ae_all_iff]
  intro j
  letI (i : J) : IsProbabilityMeasure ((μ i).map (g i)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  change ∀ᵐ c ∂Measure.infinitePi (fun i=>(μ i).map (g i)),(μ j).map (g j) {c j}≠0
  let ν := (μ j).map (g j)
  have hGood : ∀ᵐ b ∂ν,ν {b}≠0 := by
    apply ae_iff.mpr
    have e : {b | ¬ν {b}≠0} = ⋃ b : {b // ν {b}=0}, ({b.val} : Set (L j)) := by
      ext b
      simp
    rw [e]
    exact measure_iUnion_null fun b=>b.prop
  exact (measurePreserving_eval_infinitePi (fun i=>(μ i).map (g i)) j).quasiMeasurePreserving.ae
    (p := fun b=>ν {b}≠0) hGood

theorem posterior_ae_same_calendar (μ : ∀ j,Measure (X j)) [∀ j,IsProbabilityMeasure (μ j)]
    (g : ∀ j,X j→L j) :
    ∀ᵐ c ∂priorLabels μ g,∀ᵐ x ∂productPosterior μ g c,∀ j,g j (x j)=c j := by
  filter_upwards [prior_ae_label_positive μ g] with c hc
  rw [ae_all_iff]
  intro j
  change ∀ᵐ x ∂Measure.infinitePi (fun i=>atomKernel (μ i) (g i) (c i)),g j (x j)=c j
  exact (measurePreserving_eval_infinitePi (fun i=>atomKernel (μ i) (g i) (c i)) j).quasiMeasurePreserving.ae <|
    letter_fiber_full (μ j) (g j) (c j) (hc j)

variable {I : Type*} [Countable I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

def calCut (e : ∀ i,V i→ℝ) {a : ℝ} (ha : 0<a) (he : ∀ i l,a≤e i l)
    (t : ℝ) (t₀ : I→ℝ) (c : Flat V) (i : I) : ℕ :=
  firstCut (e i) ha (he i) (fun j=>c (i,j)) (t-t₀ i)

omit [Countable I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem measurable_calCut
    (e : ∀ i,V i→ℝ) {a : ℝ} (ha : 0<a) (he : ∀ i l,a≤e i l) (hM : ∀ i,Measurable (e i))
    (t : ℝ) (t₀ : I→ℝ) :
    Measurable (calCut e ha he t t₀) := by
  apply measurable_pi_lambda
  intro i
  have hf : Measurable (fun c : Flat V=>fun j=>c (i,j)) :=
    measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
  exact (measurable_find (fun x=>exists_cut (e i) ha (he i) x (t-t₀ i))
    (fun k=>measurableSet_le measurable_const (measurable_calendar_elapsed (hM i) k))).comp hf

theorem posterior_clock_actual_cuts (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (e : ∀ i,V i→ℝ)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    {a : ℝ} (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),
      ∀ᵐ x ∂productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c,
        ∀ i,stateCut s ha hD t c₀ (fun i j=>x (i,j)) i=
          calCut e ha hE t (fun i=>(c₀ i).1) c i := by
  filter_upwards [posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)] with c hc
  filter_upwards [hc] with x hx
  intro i
  exact firstCut_eq_of_letterwise (clockDuration (s i)) (e i) (fun j=>x (i,j))
    (fun j=>c (i,j)) ha (hD i) (hE i) (fun j=>by rw [hde,hx (i,j)]) (t-(c₀ i).1)

end MultiplicativeConvolutions.DependentCalendarActualCut
