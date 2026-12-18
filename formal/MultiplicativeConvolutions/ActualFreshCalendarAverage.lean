import MultiplicativeConvolutions.ActualAffineCalendarCoding
import MultiplicativeConvolutions.RenewalMarkovLaw

/-! Actual averaging of the remaining calendar after stopping. A function
of the new state and the revealed suffix averages exactly as if the
suffix calendar were fresh and independent of that state. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualFreshCalendarAverage
open Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.RenewalMarkovLaw
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {m : I→ℕ} {L : I→Type*}
  [∀ i,MeasurableSpace (L i)] [∀ i,MeasurableSingletonClass (L i)] [∀ i,Fintype (L i)]

def calendarPath (g : ∀ i,Fin (m i)→L i) (x : Path m) : Flat L := fun p=>g p.1 (x p.1 p.2)

omit [Fintype I] [∀ i,MeasurableSingletonClass (L i)] [∀ i,Fintype (L i)] in
theorem measurable_calendarPath (g : ∀ i,Fin (m i)→L i) : Measurable (calendarPath g) :=
  measurable_pi_lambda _ fun p=>(measurable_of_countable (g p.1)).comp
    ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

omit [∀ i,MeasurableSingletonClass (L i)] [∀ i,Fintype (L i)] in
theorem calendarPath_map_eq_prior (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→L i) :
    (Measure.pi (fun i=>law (μ i))).map (calendarPath g) =
      priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) := by
  rw [←original_path_unflatten μ]
  have hu : Measurable (fun (x : Letters m) i j=>x (i,j)) :=
    measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
  calc
    _ = (Measure.infinitePi (fun p : I×ℕ=>μ p.1)).map (calendarPath g ∘ (fun (x : Letters m) i j=>x (i,j))) :=
      Measure.map_map (measurable_calendarPath g) hu
    _ = _ := priorLabels_eq_map (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)

omit [Fintype I] [∀ i,MeasurableSpace (L i)] [∀ i,MeasurableSingletonClass (L i)] [∀ i,Fintype (L i)] in
theorem next_state_tail_calendar_exact (g : ∀ i,Fin (m i)→L i)
    (s : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,L i→ℝ)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    {a : ℝ} (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I) (x : Path m) :
    let c := calendarPath g x
    let k := calCut e ha hE t (fun i=>(c₀ i).1) c
    (nextCalState e σ ha hE t c₀ c,rest k c) =
      (advance s ha hD t c₀ x,calendarPath g (unused s ha hD t c₀ x)) := by
  intro c k
  apply Prod.ext
  · exact (nextCalState_exact g s e σ hde hs ha hD hE t c₀ c (fun i=>x i.1 i.2) (fun _=>rfl)).symm
  · funext p
    have hk : stateCut s ha hD t c₀ x p.1=k p.1 :=
      firstCut_eq_of_letterwise (clockDuration (s p.1)) (e p.1) (x p.1)
        (fun j=>c (p.1,j)) ha (hD p.1) (hE p.1) (fun j=>hde p.1 (x p.1 j)) _
    dsimp only [rest,calendarPath,unused]
    rw [hk]
    rfl

omit [Fintype I] [∀ i,MeasurableSingletonClass (L i)] [∀ i,Fintype (L i)] in
theorem measurable_nextCalState_and_tail (e σ : ∀ i,L i→ℝ)
    {a : ℝ} (ha : 0<a) (hE : ∀ i l,a≤e i l)
    (he : ∀ i,Measurable (e i)) (hσ : ∀ i,Measurable (σ i))
    (t : ℝ) (c₀ : State I) :
    Measurable (fun c : Flat L=>(nextCalState e σ ha hE t c₀ c,
      rest (calCut e ha hE t (fun i=>(c₀ i).1) c) c)) := by
  have hk i : Measurable (fun c : Flat L=>calCut e ha hE t (fun i=>(c₀ i).1) c i) :=
    measurable_pi_iff.mp (measurable_calCut e ha hE he t (fun i=>(c₀ i).1)) i
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    have hci : Measurable (fun c : Flat L=>fun j=>c (i,j)) :=
      measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
    have h1 := measurable_of_measurable_index (hk i)
      (fun k c=>elapsed (e i) (fun j=>c (i,j)) k)
      (fun k=>(measurable_calendar_elapsed (he i) k).comp hci)
    have h2 := measurable_of_measurable_index (hk i)
      (fun k (c : Flat L)=>∏ j∈Finset.range k,σ i (c (i,j)))
      (fun k=>Finset.measurable_prod _ fun j _=>(hσ i).comp (measurable_pi_apply (i,j)))
    exact ((measurable_const.add h1).sub_const t).prodMk (measurable_const.mul h2)
  · exact measurable_pi_lambda _ (fun p : I×ℕ=>
      measurable_of_measurable_index (Y:=L p.1) (hk p.1)
        (fun n (c : Flat L)=>c (p.1,n+p.2)) (fun n=>measurable_pi_apply (p.1,n+p.2)))

variable [∀ i,NeZero (m i)]

theorem actual_fresh_calendar_averaging (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→L i) (s : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,L i→ℝ)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    {a : ℝ} (ha : 0<a) (hD : ∀ i j,a≤clockDuration (s i) j) (hE : ∀ i l,a≤e i l)
    (t : ℝ) (c₀ : State I)
    (f : State I×Flat L→ℝ≥0∞) (hf : Measurable f) :
    let Q := priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
    let P := Measure.pi (fun i=>law (μ i))
    (∫⁻ c,f (nextCalState e σ ha hE t c₀ c,rest (calCut e ha hE t (fun i=>(c₀ i).1) c) c) ∂Q) =
      ∫⁻ x,∫⁻ c,f (advance s ha hD t c₀ x,c) ∂Q ∂P := by
  intro Q P
  have hQ : P.map (calendarPath g)=Q := calendarPath_map_eq_prior μ g
  have hg := measurable_calendarPath g
  have hObs : Measurable (fun c : Flat L=>f (nextCalState e σ ha hE t c₀ c,
      rest (calCut e ha hE t (fun i=>(c₀ i).1) c) c)) :=
    hf.comp (measurable_nextCalState_and_tail e σ ha hE
      (fun i=>measurable_of_countable _) (fun i=>measurable_of_countable _) t c₀)
  calc
    _ = ∫⁻ x,f (nextCalState e σ ha hE t c₀ (calendarPath g x),
      rest (calCut e ha hE t (fun i=>(c₀ i).1) (calendarPath g x)) (calendarPath g x)) ∂P := by
        rw [←hQ]
        exact lintegral_map hObs hg
    _ = ∫⁻ x,f (advance s ha hD t c₀ x,calendarPath g (unused s ha hD t c₀ x)) ∂P := by
      apply lintegral_congr
      intro x
      rw [next_state_tail_calendar_exact g s e σ hde hs ha hD hE t c₀ x]
    _ = ∫⁻ x,∫⁻ y,f (advance s ha hD t c₀ x,calendarPath g y) ∂P ∂P :=
      actual_joint_state_and_tail s ha hD μ t c₀ (fun z=>f (z.1,calendarPath g z.2))
        (hf.comp (measurable_fst.prodMk (hg.comp measurable_snd)))
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [←hQ]
      exact (lintegral_map (hf.comp (measurable_const.prodMk measurable_id)) hg).symm

end MultiplicativeConvolutions.ActualFreshCalendarAverage
