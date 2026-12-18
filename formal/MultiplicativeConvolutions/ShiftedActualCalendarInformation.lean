import MultiplicativeConvolutions.ActualCalendarInformationComparison
import MultiplicativeConvolutions.NearbyVectorGridInformation
import MultiplicativeConvolutions.OriginalClockBlockEntropy
import MultiplicativeConvolutions.CalendarExactInformationMeasurable
import MultiplicativeConvolutions.CalendarInformationBounds

/-! Quantized stopped-prefix information equals the original fine
entropy minus fresh tail entropy, up to the fixed shift-grid cost.
Every such finite quantization is controlled by exact information. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftedActualCalendarInformation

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
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.NearbyVectorGridInformation
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]


variable (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (e : ∀ i,V i→ℝ)
  {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def shiftedCalInfo (t r : ℝ) (v : J→ℝ) (c₀ : State I) (c : Flat V) : ℝ :=
  calFiniteInformation μ g e hδ hE t
    (fun q=>floorWord (radius B r+1) (fun j=>Real.exp r*obs P C q.1 q.2 j+v j)) c₀ c

theorem measurable_shiftedCalInfo (t r : ℝ) (v : J→ℝ) :
    Measurable (fun q : State I×Flat V=>shiftedCalInfo P C B μ g e hδ hE t r v q.1 q.2) := by
  apply measurable_calFiniteInformation μ g e hδ hE t
  exact (measurable_floorWord _).comp <| measurable_pi_lambda _ fun i=>
    (measurable_const.mul ((measurable_pi_apply i).comp (measurable_obs P C))).add_const (v i)

set_option maxHeartbeats 1200000 in
theorem shiftedCalInfo_close (hB : ∀ j,diameterBudget P C j≤B) (t r : ℝ)
    (v : J→ℝ) (hv : ∀ j,|v j|≤1) (c₀ : State I) (hc : ∀ i,|(c₀ i).2|≤1) (c : Flat V) :
    |shiftedCalInfo P C B μ g e hδ hE t r v c₀ c-realCalInfo P C B μ g e hδ hE t r c₀ c|≤
      2*Real.log (5^(Fintype.card J):ℕ) := by
  let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let w : Letters m→Prefix k (fun i=>Fin (m i)) := pre k
  let G (x : Letters m) (j : J) := Real.exp r*obs P C c₀ x j
  let F (x : Letters m) (j : J) := G x j+v j
  have hG : Measurable G := measurable_pi_lambda _ (fun j=>
    measurable_const.mul (((measurable_pi_apply j).comp (measurable_obs P C)).comp
      (measurable_const.prodMk measurable_id)))
  have hF : Measurable F := measurable_pi_lambda _ (fun j=>
    ((measurable_pi_apply j).comp hG).add_const (v j))
  have hNear : ∀ᵐ x ∂Q,∀ j,|F x j-G x j|≤(1:ℕ) := Eventually.of_forall fun x j=>by
    change |G x j+v j-G x j|≤((1:ℕ):ℝ)
    rw [show G x j+v j-G x j=v j by ring]
    simpa only [Nat.cast_one] using hv j
  have hBound (x : Letters m) (j : J) : |G x j|≤(radius B r:ℝ) := by
    unfold G
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := (readout_bound P C c₀ hc x j).trans (hB j)
    exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
      ((by nlinarith only [mul_nonneg (Real.exp_pos r).le (Nat.cast_nonneg B)] :
        Real.exp r*(B:ℝ)≤2*Real.exp r*(B:ℝ)).trans (radius_bound B r))
  have hFg : ∀ᵐ x ∂Q,∀ j,-((radius B r+1:ℕ):ℝ)≤F x j ∧ F x j≤((radius B r+1:ℕ):ℝ) :=
    Eventually.of_forall fun x j=>abs_le.mp ((abs_add_le (G x j) (v j)).trans
      (by exact_mod_cast add_le_add (hBound x j) (hv j)))
  have hGg : ∀ᵐ x ∂Q,∀ j,-(radius B r:ℝ)≤G x j ∧ G x j≤(radius B r:ℝ) :=
    Eventually.of_forall (fun x j=>abs_le.mp (hBound x j))
  change |finiteInformation Q w (floorWord (radius B r+1) ∘ F)-
      finiteInformation Q w (floorWord (radius B r) ∘ G)|≤_
  exact nearby_grid_information_bound Q w (measurable_pre k) F G hF hG 1 (radius B r+1) (radius B r)
    hNear hFg hGg

end MultiplicativeConvolutions.ShiftedActualCalendarInformation
