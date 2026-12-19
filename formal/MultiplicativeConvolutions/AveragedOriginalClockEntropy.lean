import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.ShiftAveragedEntropyContinuity

/-! Integrate the original pointwise calendar block inequality. The
law of the remainder is changed to the original fresh calendar using
the exact actual joint state/tail law, not an entropy approximation. -/
noncomputable section
namespace MultiplicativeConvolutions.AveragedOriginalClockEntropy

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i)

abbrev calLaw := priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)

def averageEntropy (t : ℝ) (c₀ : State I) : ℝ :=
  ∫ c,calEntropy P C B μ g t c₀ c ∂calLaw μ g

def logGridSize (J : Type*) [Fintype J] (B : ℕ) (t : ℝ) : ℝ :=
  Real.log (Fintype.card (GridWord J (radius B t)))

theorem calendar_entropy_band (t : ℝ) (c₀ : State I) (c : Flat V) :
    0≤calEntropy P C B μ g t c₀ c ∧ calEntropy P C B μ g t c₀ c≤logGridSize J B t := by
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let F (x : Letters m) := floorWord (radius B t) (fun j=>Real.exp t*obs P C c₀ x j)
  have hF : Measurable F := (measurable_floorWord _).comp <| measurable_pi_lambda _ fun j=>
    measurable_const.mul ((measurable_pi_apply j).comp ((measurable_obs P C).comp
      ((measurable_const : Measurable (fun _ : Letters m=>c₀)).prodMk measurable_id)))
  exact ⟨obsEntropy_nonnegative Q F,obsEntropy_le_log Q F hF⟩

theorem measurable_averageEntropy (t : ℝ) : Measurable (averageEntropy P C B μ g t) :=
  (measurable_calEntropy P C B μ g t).stronglyMeasurable.integral_prod_right'.measurable

theorem average_eq_toReal (t : ℝ) (c₀ : State I) :
    averageEntropy P C B μ g t c₀ =
      (∫⁻ c,ENNReal.ofReal (calEntropy P C B μ g t c₀ c) ∂calLaw μ g).toReal :=
  integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun c=>(calendar_entropy_band P C B μ g t c₀ c).1)
    ((measurable_calEntropy P C B μ g t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem average_nonnegative (t : ℝ) (c₀ : State I) : 0≤averageEntropy P C B μ g t c₀ := by
  rw [average_eq_toReal]
  exact ENNReal.toReal_nonneg

theorem average_le_log (t : ℝ) (c₀ : State I) :
    averageEntropy P C B μ g t c₀≤logGridSize J B t := by
  have h0 : 0≤logGridSize J B t := Real.log_natCast_nonneg _
  rw [average_eq_toReal]
  have hb : (∫⁻ c,ENNReal.ofReal (calEntropy P C B μ g t c₀ c) ∂calLaw μ g)≤
      ENNReal.ofReal (logGridSize J B t) :=
    (lintegral_mono fun c=>ENNReal.ofReal_le_ofReal (calendar_entropy_band P C B μ g t c₀ c).2).trans_eq
      (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal h0)

theorem integrable_calendar_entropy {Z : Type*} [MeasurableSpace Z]
    (Q : Measure Z) [IsFiniteMeasure Q] (t : ℝ) (F : Z→State I×Flat V) (hF : Measurable F) :
    Integrable (fun z=>calEntropy P C B μ g t (F z).1 (F z).2) Q := by
  refine (integrable_const (logGridSize J B t)).mono'
    ((measurable_calEntropy P C B μ g t).comp hF).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z=>by
    rw [Real.norm_of_nonneg (calendar_entropy_band P C B μ g t (F z).1 (F z).2).1]
    exact (calendar_entropy_band P C B μ g t (F z).1 (F z).2).2

variable [∀ i,NeZero (m i)]
    (s : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j))
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)

include hde hs in
theorem average_revealed_tail (t u : ℝ) (c₀ : State I) :
    (∫ c,calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c)
      (rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c) ∂calLaw μ g)=
      ∫ x,averageEntropy P C B μ g u (advance s hδ hD t c₀ x) ∂Measure.pi (fun i=>law (μ i)) := by
  let F c := (nextCalState e σ hδ hE t c₀ c,rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
  have hF : Measurable F := measurable_nextCalState_and_tail e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t c₀
  have hM : Measurable (fun x : Path m=>advance s hδ hD t c₀ x) :=
    (measurable_advance s hδ hD t).comp (measurable_const.prodMk measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun c=>(calendar_entropy_band P C B μ g u (F c).1 (F c).2).1)
      ((measurable_calEntropy P C B μ g u).comp hF).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>average_nonnegative P C B μ g u _)
      ((measurable_averageEntropy P C B μ g u).comp hM).aestronglyMeasurable]
  congr 1
  calc
    _ = ∫⁻ x,∫⁻ c,ENNReal.ofReal (calEntropy P C B μ g u (advance s hδ hD t c₀ x) c) ∂calLaw μ g
        ∂Measure.pi (fun i=>law (μ i)) :=
      actual_fresh_calendar_averaging μ g s e σ hde hs hδ hD hE t c₀
        (fun p=>ENNReal.ofReal (calEntropy P C B μ g u p.1 p.2)) (measurable_calEntropy P C B μ g u).ennreal_ofReal
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [average_eq_toReal]
      symm
      apply ENNReal.ofReal_toReal
      apply ne_of_lt
      calc
        _ ≤ ENNReal.ofReal (logGridSize J B u) :=
          (lintegral_mono fun c=>ENNReal.ofReal_le_ofReal (calendar_entropy_band P C B μ g u _ c).2).trans_eq
            (by simp)
        _ < ∞ := ENNReal.ofReal_lt_top

include hde hs hE in
theorem averaged_original_clock_superadditivity (hB : ∀ j,diameterBudget P C j≤B)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hs₀ : ∀ i j,0 < |s i j|) (t u : ℝ) (ht : 0≤t) (hu : 0≤u)
    (c₀ : State I) (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) :
    averageEntropy P C B μ g (t+u) c₀≥averageEntropy P C B μ g t c₀+
      (∫ x,averageEntropy P C B μ g u (advance s hδ hD t c₀ x) ∂Measure.pi (fun i=>law (μ i)))-blockCost J B := by
  let Q := calLaw μ g
  let F c := (nextCalState e σ hδ hE t c₀ c,rest (calCut e hδ hE t (fun i=>(c₀ i).1) c) c)
  have hF : Measurable F := measurable_nextCalState_and_tail e σ hδ hE
    (fun i=>measurable_of_countable (e i)) (fun i=>measurable_of_countable (σ i)) t c₀
  have hI (r : ℝ) : Integrable (fun c=>calEntropy P C B μ g r c₀ c) Q :=
    integrable_calendar_entropy P C B μ g Q r (fun c=>(c₀,c)) (measurable_const.prodMk measurable_id)
  have hR : Integrable (fun c=>calEntropy P C B μ g u (F c).1 (F c).2) Q :=
    integrable_calendar_entropy P C B μ g Q u F hF
  have h := integral_mono_ae (((hI t).add hR).sub (integrable_const (blockCost J B))) (hI (t+u))
    (original_calendar_block_entropy P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE t u ht hu c₀ hc hc₀)
  rw [integral_sub' ((hI t).add hR) (integrable_const (blockCost J B)),integral_add' (hI t) hR,integral_const] at h
  change _ ≤ averageEntropy P C B μ g (t+u) c₀ at h
  have hconst : Q.real Set.univ=1 := by simp [Q]
  rw [hconst,one_smul] at h
  change averageEntropy P C B μ g t c₀+
    (∫ c,calEntropy P C B μ g u (F c).1 (F c).2 ∂Q)-blockCost J B≤_ at h
  rw [average_revealed_tail P C B μ g s e σ hde hs hδ hD hE t u c₀] at h
  exact h

end MultiplicativeConvolutions.AveragedOriginalClockEntropy
