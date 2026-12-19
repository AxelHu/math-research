import MultiplicativeConvolutions.ActualCalendarInformationComparison
import MultiplicativeConvolutions.CalendarGeometryHit
import MultiplicativeConvolutions.ActualProjectionConditionalEntropy
import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.CalendarExactInformationMeasurable
import MultiplicativeConvolutions.CalendarInformationBounds

/-! Quantized stopped-prefix information equals the original fine
entropy minus fresh tail entropy, up to the fixed shift-grid cost.
Every such finite quantization is controlled by exact information. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalProjectedConditionalGrid

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.StoppedAffineGridEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.DyadicFiniteInformation
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.ActualProjectionConditionalEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

variable [∀ i,NeZero (m i)]

set_option maxHeartbeats 1600000 in
theorem supported_original_information_grid_gap
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (ht : 0≤t) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) (c : Flat V) (hC : supportedCalendar μ g c) :
      let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
      |calEntropy P C B μ g (t+u) c₀ c-
        calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-
        realCalInfo P C B μ g e hδ hE t (t+u) c₀ c|≤Real.log (5^(Fintype.card J):ℕ) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  have hObs := supported_calendar_observation_split P C μ g e σ hδ hE s b hMaps hde hs hD t c₀ c hC
  have hC' := posterior_support_pointwise μ g c hC
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let c₁ := nextCalState e σ hδ hE t c₀ c
  let W : Measure (Prefix k (fun i=>Fin (m i))) := Measure.infinitePi (fun p : Σ i,Fin (k i)=>atomKernel (μ p.1) (g p.1) (c (p.1,p.2.val)))
  have hsplit := dependent_stopped_posterior_split μ g (calCut e hδ hE t (fun i=>(c₀ i).1)) c
  change (κ c).map (fun x : Letters m=>(pre k x,rest k x))=W.prod (κ (rest k c)) at hsplit
  haveI : IsProbabilityMeasure W := inferInstanceAs <| IsProbabilityMeasure (Measure.infinitePi _)
  have hcValid : ∀ i,|(c₀ i).2|≤1 := by
    intro i
    rw [hc i,←Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (hc₀ i)
  obtain ⟨x,hx⟩ := hC'.exists
  have hc₁ : ∀ i,|(c₁ i).2|≤1 := by
    change ∀ i,|(nextCalState e σ hδ hE t c₀ c i).2|≤1
    rw [←nextCalState_exact g s e σ hde hs hδ hD hE t c₀ c x hx]
    exact actual_advance_slope_le_one s hs₀ hδ hD t c₀ hc _
  let F := obs P C c₀
  let G := obs P C c₁
  let Z := fun w=>matrixRead P (centerFromWord C c₀ (n:=k) w)
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hD₁ y j : |G y j|≤(B:ℝ) := (readout_bound P C c₁ hc₁ y j).trans (hB j)
  have hD₀ y j : |F y j|≤(B:ℝ) := (readout_bound P C c₀ hcValid y j).trans (hB j)
  have hZ w j : |Z w j|≤(B:ℝ) := (prefix_center_bound P C c₀ hcValid w j).trans (hB j)
  have hA : ∀ᵐ x ∂κ c,∀ j,F x j=Z (pre k x) j+(Real.exp t)⁻¹*G (rest k x) j := by
    filter_upwards [hObs] with x hx j
    rw [←Real.exp_neg]
    exact hx j
  have hBound (τ : ℝ) {z : ℝ} (hz : |z|≤B) :
      -(radius B τ:ℝ)≤Real.exp τ*z ∧ Real.exp τ*z≤(radius B τ:ℝ) := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp τ*(B:ℝ) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ ≤ 2*Real.exp τ*(B:ℝ) := by nlinarith [mul_nonneg (Real.exp_pos τ).le (show 0≤(B:ℝ) by positivity)]
      _ ≤ _ := radius_bound B τ
  have hShift (y : Letters m) (w : Prefix k (fun i=>Fin (m i))) (j : J) :
      -(radius B (t+u):ℝ)≤Real.exp u*G y j+Real.exp t*Real.exp u*Z w j ∧
        Real.exp u*G y j+Real.exp t*Real.exp u*Z w j≤(radius B (t+u):ℝ) := by
    rw [←Real.exp_add]
    apply abs_le.mp
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp u*(B:ℝ)+Real.exp (t+u)*(B:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hD₁ y j) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (hZ w j) (Real.exp_pos _).le)
      _ ≤ 2*Real.exp (t+u)*(B:ℝ) := by
        have hEU : Real.exp u≤Real.exp (t+u) := Real.exp_le_exp.mpr (by linarith)
        linarith only [mul_le_mul_of_nonneg_right hEU (show 0≤(B:ℝ) by positivity)]
      _ ≤ _ := radius_bound B (t+u)
  have hFine : ∀ᵐ x ∂κ c,∀ j,-(radius B (t+u):ℝ)≤Real.exp (t+u)*F x j ∧
      Real.exp (t+u)*F x j≤(radius B (t+u):ℝ) :=
    Eventually.of_forall fun x j=>hBound (t+u) (hD₀ x j)
  have h := affine_prefix_grid_information (κ c) W (κ (rest k c)) (pre k)
    (measurable_pre k) (rest k) (measurable_rest k) hsplit F hF G hG Z
    (Real.exp_pos t) (Real.exp_pos u) hA (radius B (t+u)) (radius B u)
    (Eventually.of_forall hShift) (Eventually.of_forall fun y j=>hBound u (hD₁ y j))
  rw [←Real.exp_add] at h
  exact h


variable (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (e σ : ∀ i,V i→ℝ)
  {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)

def clockGridLabel (t : ℝ) (c₀ : State I) (x : Letters m) : GridWord J (radius B t) :=
  floorWord (radius B t) (fun j=>Real.exp t*obs P C c₀ x j)

omit [Fintype J] [∀ i,NeZero (m i)] in
theorem measurable_clockGridLabel (t : ℝ) (c₀ : State I) :
    Measurable (clockGridLabel P C B t c₀) :=
  (measurable_floorWord _).comp <| measurable_pi_lambda _ (fun j=>
    measurable_const.mul (((measurable_pi_apply j).comp (measurable_obs P C)).comp
      (measurable_const.prodMk measurable_id)))

include hMaps hde hs hs₀ hD in
theorem conditional_grid_given_prefix_tail (hB : ∀ j,diameterBudget P C j≤B)
    (t u : ℝ) (ht : 0≤t) (c₀ : State I) (hc : validSlope c₀) (hDelay : ∀ i,0≤(c₀ i).1)
    (c : Flat V) (hC : supportedCalendar μ g c) :
    let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
    |conditionalEntropy (joint Q (pre (X:=fun i=>Fin (m i)) k) (clockGridLabel P C B (t+u) c₀))-
      calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)|≤Real.log (5^(Fintype.card J):ℕ) := by
  intro k Q
  have h := supported_original_information_grid_gap P C B hB μ g b s hMaps e σ hde hs hs₀ hδ hD hE
    t u ht c₀ hc hDelay c hC
  let F := clockGridLabel P C B (t+u) c₀
  have hG : calEntropy P C B μ g (t+u) c₀ c-realCalInfo P C B μ g e hδ hE t (t+u) c₀ c=
      conditionalEntropy (joint Q (pre (X:=fun i=>Fin (m i)) k) F) := by
    change obsEntropy Q F-(obsEntropy Q F-conditionalEntropy (joint Q (pre (X:=fun i=>Fin (m i)) k) F))=_
    ring
  have H : |(calEntropy P C B μ g (t+u) c₀ c-realCalInfo P C B μ g e hδ hE t (t+u) c₀ c)-
      calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)|≤Real.log (5^(Fintype.card J):ℕ) := by
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  rwa [hG] at H

set_option maxHeartbeats 1800000 in
include hMaps hde hs hs₀ hD in
theorem mixed_conditional_grid_tail_lower (R : J→I→ℝ)
    (hB : ∀ j,diameterBudget P C j≤B) (hR : ∀ j,diameterBudget R C j≤B)
    (t u : ℝ) (ht : 0≤t) (c₀ : State I) (hc : validSlope c₀) (hDelay : ∀ i,0≤(c₀ i).1)
    (c : Flat V) (hC : supportedCalendar μ g c) :
    let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
    calEntropy R C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-
      logGridSize J B 0-2*Real.log (5^(Fintype.card J):ℕ) ≤
      conditionalEntropy (joint Q (clockGridLabel P C B t c₀) (clockGridLabel R C B (t+u) c₀)) := by
  intro k Q
  let w : Letters m→Prefix k (fun i=>Fin (m i)) := pre k
  let f := clockGridLabel P C B t c₀
  let g₀ := clockGridLabel R C B (t+u) c₀
  have hFine := conditional_grid_given_prefix_tail R C B μ g e σ hδ hE s b hD hMaps hde hs hs₀
    hR t u ht c₀ hc hDelay c hC
  have hCoarse := conditional_grid_given_prefix_tail P C B μ g e σ hδ hE s b hD hMaps hde hs hs₀
    hB t 0 ht c₀ hc hDelay c hC
  have hBound := (calendar_entropy_band P C B μ g 0 (nextCalState e σ hδ hE t c₀ c) (rest k c)).2
  have hCond := actual_conditional_labels_compare Q w f g₀ (measurable_pre k)
    (measurable_clockGridLabel P C B t c₀) (measurable_clockGridLabel R C B (t+u) c₀)
  have hFine' : calEntropy R C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-
      Real.log (5^(Fintype.card J):ℕ)≤conditionalEntropy (joint Q w g₀) :=
    by linarith only [(abs_le.mp hFine).1]
  have hCoarse' : conditionalEntropy (joint Q w f)≤logGridSize J B 0+Real.log (5^(Fintype.card J):ℕ) :=
    by
      have hUpper :
          conditionalEntropy (joint Q w (clockGridLabel P C B (t+0) c₀)) -
          calEntropy P C B μ g 0 (nextCalState e σ hδ hE t c₀ c) (rest k c) ≤
            Real.log (5^(Fintype.card J):ℕ) := (abs_le.mp hCoarse).2
      let ent (r : ℝ) := conditionalEntropy (joint Q w (clockGridLabel P C B r c₀))
      change ent (t+0) - _ ≤ _ at hUpper
      rw [add_zero] at hUpper
      change conditionalEntropy (joint Q w f) - _ ≤ _ at hUpper
      linarith only [hUpper,hBound]
  linarith only [hCond,hFine',hCoarse']

end MultiplicativeConvolutions.OriginalProjectedConditionalGrid
