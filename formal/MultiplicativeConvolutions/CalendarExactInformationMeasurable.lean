import MultiplicativeConvolutions.ActualCalendarInformationAdditivity
import MultiplicativeConvolutions.ActualFiniteInformationMeasurable

/-! The exact information of the original clock and its full calendar
is a jointly measurable function of state and calendar on the bounded
physical-slope domain. The extension by zero is measurable everywhere. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarExactInformationMeasurable

open Set Filter MeasureTheory ProbabilityTheory Topology
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.DyadicFiniteInformation
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def boundedSlope (c₀ : State I) : Prop := ∀ i,|(c₀ i).2|≤1

theorem measurableSet_boundedSlope : MeasurableSet {c₀ : State I|boundedSlope c₀} := by
  have e : {c₀ : State I | boundedSlope c₀} = ⋂ i,{c₀ : State I | |(c₀ i).2| ≤ 1} := by
    ext c₀
    simp only [mem_setOf_eq,mem_iInter,boundedSlope]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  have h : Measurable (fun c₀ : State I=>(c₀ i).2) :=
    (measurable_snd : Measurable (Prod.snd : ℝ×ℝ→ℝ)).comp (measurable_pi_apply i)
  exact measurableSet_le (continuous_abs.measurable.comp h) measurable_const

def safeCalExactInfo (t : ℝ) (c₀ : State I) (c : Flat V) : ℝ :=
  if boundedSlope c₀ then calExactInfo P C μ g e hδ hE t c₀ c else 0

def dyadicCalInfo (t : ℝ) (n : ℕ) (c₀ : State I) (c : Flat V) : ℝ :=
  calFiniteInformation μ g e hδ hE t (fun q=>finiteDyadic (obs P C q.1) B n q.2) c₀ c

theorem measurable_dyadicCalInfo (t : ℝ) (n : ℕ) :
    Measurable (fun q : State I×Flat V=>dyadicCalInfo P C B μ g e hδ hE t n q.1 q.2) := by
  apply measurable_calFiniteInformation μ g e hδ hE t
  exact (measurable_floorWord _).comp <| measurable_pi_lambda _ fun i=>
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_obs P C))

theorem dyadicCalInfo_tendsto (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) (c₀ : State I) (c : Flat V)
    (hc : boundedSlope c₀) :
    Tendsto (fun n=>dyadicCalInfo P C B μ g e hδ hE t n c₀ c) atTop
      (𝓝 (calExactInfo P C μ g e hδ hE t c₀ c)) := by
  let F := obs P C c₀
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  apply dyadic_finiteInformation_tendsto _ F hF B
  · exact fun x i=>abs_le.mp ((readout_bound P C c₀ hc x i).trans (hB i))
  · apply measurable_pre

theorem measurable_safeCalExactInfo (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) :
    Measurable (fun q : State I×Flat V=>safeCalExactInfo P C μ g e hδ hE t q.1 q.2) := by
  let f (n : ℕ) (q : State I×Flat V) :=
    if boundedSlope q.1 then dyadicCalInfo P C B μ g e hδ hE t n q.1 q.2 else 0
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.ite (measurable_fst measurableSet_boundedSlope)
      (measurable_dyadicCalInfo P C B μ g e hδ hE t n) measurable_const
  apply measurable_of_tendsto_metrizable hf
  apply tendsto_pi_nhds.mpr
  intro q
  by_cases hc : boundedSlope q.1
  · simpa only [f,safeCalExactInfo,if_pos hc] using
      dyadicCalInfo_tendsto P C B μ g e hδ hE hB t q.1 q.2 hc
  · simp only [f,safeCalExactInfo,if_neg hc,tendsto_const_nhds]

end MultiplicativeConvolutions.CalendarExactInformationMeasurable
