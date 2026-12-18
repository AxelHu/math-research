import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.CalendarExactInformationMeasurable
import MultiplicativeConvolutions.CalendarInformationBounds

/-! Quantized stopped-prefix information equals the original fine
entropy minus fresh tail entropy, up to the fixed shift-grid cost.
Every such finite quantization is controlled by exact information. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualCalendarInformationComparison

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
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.DyadicFiniteInformation
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ExactObservationEntropy
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

def realCalInfo (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ)
    {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
    (t r : ℝ) (c₀ : State I) (c : Flat V) : ℝ :=
  calFiniteInformation μ g e hδ hE t
    (fun q=>floorWord (radius B r) (fun j=>Real.exp r*obs P C q.1 q.2 j)) c₀ c

theorem measurable_realCalInfo (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ)
    {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l) (t r : ℝ) :
    Measurable (fun q : State I×Flat V=>realCalInfo P C B μ g e hδ hE t r q.1 q.2) := by
  apply measurable_calFiniteInformation μ g e hδ hE t
  exact (measurable_floorWord _).comp <| measurable_pi_lambda _ fun i=>
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_obs P C))

set_option maxHeartbeats 1000000 in
theorem realCalInfo_nonneg_le_exact (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ)
    {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l) (t r : ℝ) (c₀ : State I) (c : Flat V) :
    0≤realCalInfo P C B μ g e hδ hE t r c₀ c ∧
      realCalInfo P C B μ g e hδ hE t r c₀ c≤calExactInfo P C μ g e hδ hE t c₀ c := by
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let F := obs P C c₀
  let G (x : J→ℝ) := floorWord (radius B r) (fun j=>Real.exp r*x j)
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_floorWord _).comp <| measurable_pi_lambda _ fun i=>
    measurable_const.mul (measurable_pi_apply i)
  let w : Letters m→Prefix k (fun i=>Fin (m i)) := pre k
  have hw : Measurable w := measurable_pre k
  change 0≤finiteInformation κ w (G ∘ F) ∧
    finiteInformation κ w (G ∘ F)≤labelInformation κ (MeasurableSpace.comap F inferInstance) w
  exact ⟨finiteInformation_nonnegative κ w (G ∘ F) hw (hG.comp hF),
    quantization_information_le_exact κ F hF G hG w hw⟩

variable [∀ i,NeZero (m i)]

set_option maxHeartbeats 1600000 in
theorem original_calendar_information_grid_gap
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (ht : 0≤t) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),
      let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
      |calEntropy P C B μ g (t+u) c₀ c-
        calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-
        realCalInfo P C B μ g e hδ hE t (t+u) c₀ c|≤Real.log (5^(Fintype.card J):ℕ) := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  have haff := posterior_actual_affine_split μ C b s hMaps g e σ hde hs hδ hD hE t c₀
  have hcal := posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  filter_upwards [haff,hcal] with c hF' hC'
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
    filter_upwards [hF'] with x hx j
    unfold F G Z obs
    rw [←Real.exp_neg,←matrixRead_add_scaled]
    congr 1
    funext i
    exact hx i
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

end MultiplicativeConvolutions.ActualCalendarInformationComparison
