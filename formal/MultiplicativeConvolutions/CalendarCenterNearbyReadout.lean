import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.NearbyVectorGridEntropy

/-! Nearby observation matrices change a fixed-block stopped-center
entropy by a bounded constant independent of block length. This
permits a single finite net at the block scale, not the final scale. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarCenterNearbyReadout

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.NearbyVectorGridEntropy
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

omit [Fintype J] [∀ i,NeZero (m i)] in
theorem matrixRead_sub_matrix (P P' : J→I→ℝ) (u : I→ℝ) (j : J) :
    matrixRead P u j-matrixRead P' u j=matrixRead (fun a k=>P a k-P' a k) u j := by
  unfold matrixRead
  simp only [sub_mul,Finset.sum_sub_distrib]

set_option maxHeartbeats 1100000 in
theorem centerCalEntropy_close_readout (P P' : J→I→ℝ)
    (hP : ∀ j,diameterBudget P C j≤B) (hP' : ∀ j,diameterBudget P' C j≤B)
    (t : ℝ) (c₀ : State I) (c : Flat V) (hS : ∀ i,|(c₀ i).2|≤1)
    (hNear : ∀ j, Real.exp t*diameterBudget (fun a i=>P a i-P' a i) C j≤1) :
    |centerCalEntropy P C B μ g e hδ hE t c₀ c-centerCalEntropy P' C B μ g e hδ hE t c₀ c|≤
      centerCost J 1 := by
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
  let w : Letters m→Prefix k (fun i=>Fin (m i)) := pre k
  have hw : Measurable w := measurable_pre k
  let Z (R : J→I→ℝ) (u : Prefix k (fun i=>Fin (m i))) j :=
    Real.exp t*matrixRead R (centerFromWord C c₀ u) j
  have hz (R : J→I→ℝ) : Measurable (Z R) := measurable_of_countable _
  have hDist (x : Letters m) (j : J) : |Z P (w x) j-Z P' (w x) j|≤1 := by
    unfold Z
    rw [←mul_sub,matrixRead_sub_matrix,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (prefix_center_bound (fun a i=>P a i-P' a i) C c₀ hS (w x) j)
      (Real.exp_pos _).le).trans (hNear j)
  have hCap (R : J→I→ℝ) (hR : ∀ j,diameterBudget R C j≤B) (x : Letters m) (j : J) :
      -(radius B t:ℝ)≤Z R (w x) j ∧ Z R (w x) j≤(radius B t:ℝ) := by
    apply abs_le.mp
    unfold Z
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp t*(B:ℝ) := mul_le_mul_of_nonneg_left ((prefix_center_bound R C c₀ hS (w x) j).trans (hR j))
        (Real.exp_pos _).le
      _ ≤ 2*Real.exp t*(B:ℝ) := by nlinarith only [mul_nonneg (Real.exp_pos t).le (show 0≤(B:ℝ) by positivity)]
      _ ≤ _ := radius_bound B t
  change |obsEntropy κ (floorWord (radius B t) ∘ (Z P ∘ w))-obsEntropy κ (floorWord (radius B t) ∘ (Z P' ∘ w))|≤_
  exact nearby_grid_entropy_bound κ (Z P ∘ w) (Z P' ∘ w) ((hz P).comp hw) ((hz P').comp hw)
    1 (radius B t) (radius B t) (Eventually.of_forall fun x i=>by simpa only [Nat.cast_one,Function.comp_apply] using hDist x i) (Eventually.of_forall (hCap P hP))
    (Eventually.of_forall (hCap P' hP'))

end MultiplicativeConvolutions.CalendarCenterNearbyReadout
