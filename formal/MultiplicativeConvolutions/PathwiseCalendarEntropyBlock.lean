import MultiplicativeConvolutions.OriginalClockBlockEntropy

/-! The block entropy estimate holds for every supported full
calendar, uniformly in the physical starting state. The same full
measure event can be used for every block of the original path. -/
noncomputable section
namespace MultiplicativeConvolutions.PathwiseCalendarEntropyBlock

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
open MultiplicativeConvolutions.CalendarPosteriorSupport
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

def supportedCalendar (μ : ∀ i,Measure (Fin (m i))) (g : ∀ i,Fin (m i)→V i) (c : Flat V) : Prop :=
  ∀ p : I×ℕ,((μ p.1).map (g p.1)) {c p}≠0

omit [∀ i,MeasurableSingletonClass (V i)] in
theorem supportedCalendar_ae (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),supportedCalendar μ g c :=
  prior_ae_label_positive (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)

omit [Fintype I] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem supportedCalendar_tail (μ : ∀ i,Measure (Fin (m i))) (g : ∀ i,Fin (m i)→V i)
    (c : Flat V) (k : I→ℕ) (hc : supportedCalendar μ g c) :
    supportedCalendar μ g (rest k c) := fun p=>hc (p.1,k p.1+p.2)

theorem posterior_support_pointwise (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (c : Flat V) (hc : supportedCalendar μ g c) :
    ∀ᵐ x ∂productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c,∀ p : I×ℕ,g p.1 (x p)=c p := by
  rw [ae_all_iff]
  intro p
  change ∀ᵐ x ∂Measure.infinitePi (fun q : I×ℕ=>atomKernel (μ q.1) (g q.1) (c q)),
    g p.1 (x p)=c p
  exact (measurePreserving_eval_infinitePi (fun q : I×ℕ=>atomKernel (μ q.1) (g q.1) (c q)) p).quasiMeasurePreserving.ae
    (letter_fiber_full (μ p.1) (g p.1) (c p) (hc p))

variable [∀ i,NeZero (m i)]

set_option maxHeartbeats 1000000 in
theorem original_supported_calendar_block_entropy
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (ht : 0≤t) (hu : 0≤u) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) (c : Flat V) (hSup : supportedCalendar μ g c) :
      let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
      calEntropy P C B μ g (t+u) c₀ c≥ calEntropy P C B μ g t c₀ c+
        calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-blockCost J B := by
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let c₁ := nextCalState e σ hδ hE t c₀ c
  have hC' := posterior_support_pointwise μ g c hSup
  have hF' : ∀ᵐ x ∂κ c,∀ i,
      centeredObserved C c₀ x i=centerFromWord C c₀ (pre k x) i+
        Real.exp (-t)*centeredObserved C c₁ (rest k x) i := by
    filter_upwards [hC'] with x hx i
    have hCut (i : I) : stateCut s hδ hD t c₀ (fun i j=>x (i,j)) i=k i :=
      firstCut_eq_of_letterwise (clockDuration (s i)) (e i) (fun j=>x (i,j))
        (fun j=>c (i,j)) hδ (hD i) (hE i) (fun j=>by rw [hde,hx (i,j)]) _
    unfold c₁
    rw [←nextCalState_exact g s e σ hde hs hδ hD hE t c₀ c x hx]
    exact actual_affine_after_cut C b s hMaps hδ hD t c₀ x k hCut i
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
  have H := affine_stopped_entropy_superadditivity (κ c) W (κ (rest k c)) (pre k)
    (measurable_pre k) (rest k) (measurable_rest k) hsplit F hF G hG Z
    (Real.exp_pos t) (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr hu) hA
    B (radius B t) (radius B (t+u)) (radius B u) hD₁
    (Eventually.of_forall fun y j=>hBound t (hD₀ y j))
    (Eventually.of_forall fun y j=>by rw [←Real.exp_add]; exact hBound (t+u) (hD₀ y j))
    (Eventually.of_forall hShift)
    (Eventually.of_forall fun y j=>hBound u (hD₁ y j))
  rw [←Real.exp_add] at H
  change (obsEntropy (κ c) (fun x=>floorWord (radius B (t+u)) (fun i=>Real.exp (t+u)*F x i))) ≥
    (obsEntropy (κ c) (fun x=>floorWord (radius B t) (fun i=>Real.exp t*F x i)))+
    (obsEntropy (κ (rest k c)) (fun y=>floorWord (radius B u) (fun i=>Real.exp u*G y i)))-blockCost J B
  unfold blockCost
  linarith only [H]

end MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
