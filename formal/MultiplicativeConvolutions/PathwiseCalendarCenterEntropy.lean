import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.PathwiseCalendarEntropyBlock

/-! A calendar with positive realized one-letter probabilities
allows simultaneous center comparison and renewal recursion in all
blocks. This avoids choosing a new exceptional event after each cut. -/
noncomputable section
namespace MultiplicativeConvolutions.PathwiseCalendarCenterEntropy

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
open MultiplicativeConvolutions.NearbyVectorGridEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]

variable [∀ i,NeZero (m i)]

set_option maxHeartbeats 1500000 in
theorem supported_calendar_center_entropy_close
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ)
    (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (t : ℝ) (c₀ : State I) (hc : validSlope c₀) (hc₀ : ∀ i,0≤(c₀ i).1)
    (c : Flat V) (hSup : supportedCalendar μ g c) :
      |calEntropy P C B μ g t c₀ c-centerCalEntropy P C B μ g e hδ hE t c₀ c|≤centerCost J B := by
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
  let F' (x : Letters m) := fun j=>Real.exp t*F x j
  let Z' (x : Letters m) := fun j=>Real.exp t*Z (pre k x) j
  have hF' : Measurable F' := measurable_pi_lambda _ fun j=>
    measurable_const.mul ((measurable_pi_apply j).comp hF)
  have hZ' : Measurable Z' := measurable_pi_lambda _ fun j=>
    measurable_const.mul (((measurable_pi_apply j).comp (measurable_of_countable Z)).comp (measurable_pre k))
  have hDist : ∀ᵐ x ∂κ c,∀ j,|F' x j-Z' x j|≤B := by
    filter_upwards [hA] with x hx j
    have hEq : F' x j-Z' x j=G (rest k x) j := by
      change Real.exp t*F x j-Real.exp t*Z (pre k x) j=_
      rw [hx j]
      field_simp [(Real.exp_pos _).ne']
      ring
    rw [hEq]
    exact hD₁ _ _
  exact nearby_grid_entropy_bound (κ c) F' Z' hF' hZ' B (radius B t) (radius B t) hDist
    (Eventually.of_forall fun x j=>hBound t (hD₀ x j))
    (Eventually.of_forall fun x j=>hBound t (hZ (pre k x) j))

end MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
