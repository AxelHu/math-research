import MultiplicativeConvolutions.ClockMatrixObservations
import MultiplicativeConvolutions.StoppedAffineGridEntropy
import MultiplicativeConvolutions.ConditionalGridEntropy
import MultiplicativeConvolutions.ActualFreshCalendarAverage

/-! The original clock and original coding satisfy the conditional
one-block grid entropy inequality, almost surely over the complete
calendar. No replacement by a finite posterior or an artificial
independent clock is made. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalClockBlockEntropy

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
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

def radius (B : ℕ) (t : ℝ) : ℕ := ⌈2*Real.exp t*(B:ℝ)⌉₊

theorem radius_bound (B : ℕ) (t : ℝ) : 2*Real.exp t*(B:ℝ)≤(radius B t:ℝ) :=
  Nat.le_ceil _

def blockCost (J : Type*) [Fintype J] (B : ℕ) : ℝ :=
  Real.log ((2*(B+1)+1)^(Fintype.card J):ℕ)+2*Real.log (5^(Fintype.card J):ℕ)

def calEntropy (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (t : ℝ) (c₀ : State I) (c : Flat V) : ℝ :=
  obsEntropy (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
    (fun x=>floorWord (radius B t) (fun j=>Real.exp t*obs P C c₀ x j))

theorem measurable_calEntropy (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (t : ℝ) :
    Measurable (fun q : State I×Flat V=>calEntropy P C B μ g t q.1 q.2) := by
  let K := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let f (z : State I×Letters m) := floorWord (radius B t) (fun j=>Real.exp t*obs P C z.1 z.2 j)
  have hf : Measurable f := (measurable_floorWord _).comp <| measurable_pi_lambda _ fun j=>
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_obs P C))
  exact measurable_conditionalGridEntropy K f hf

variable [∀ i,NeZero (m i)]

theorem original_calendar_block_entropy
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (ht : 0≤t) (hu : 0≤u) (c₀ : State I)
    (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1) :
    ∀ᵐ c ∂priorLabels (fun p : I×ℕ=>μ p.1) (fun p=>g p.1),
      let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
      calEntropy P C B μ g (t+u) c₀ c≥ calEntropy P C B μ g t c₀ c+
        calEntropy P C B μ g u (nextCalState e σ hδ hE t c₀ c) (rest k c)-blockCost J B := by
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

end MultiplicativeConvolutions.OriginalClockBlockEntropy
