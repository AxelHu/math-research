import MultiplicativeConvolutions.TaggedEndpointLists
import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! The unbounded integer report at unit mesh and zero shift equals
the original center-observation entropy, with the real conditional
prefix probabilities. Clipping in the older center formula is inactive. -/
noncomputable section
namespace MultiplicativeConvolutions.UnitPrefixCenterEntropy
open MeasureTheory Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical BigOperators ENNReal

variable {W A : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype A]
theorem report_eq_obsEntropy (Q : Measure W) [IsFiniteMeasure Q] (f : W→A) :
    H (fun w=>(Q {w}).toReal) f=obsEntropy Q f := by
  rw [H_finite]
  congr 1
  funext a
  unfold mass obsWeight
  rw [←ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _),sum_measure_singleton]
  congr 2
  ext w
  simp

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

theorem raw_unit_eq_center (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
    (n : ℝ) (z : State I×Flat V) (hz : ∀ i,|(z.1 i).2|≤1) :
    let k := calCut e hδ hE n (fun i=>(z.1 i).1) z.2
    raw P C μ g z.1 z.2 k n 1 0=centerCalEntropy P C B μ g e hδ hE n z.1 z.2 := by
  intro k
  haveI : IsProbabilityMeasure (prefixPosterior μ g k z.2) := by unfold prefixPosterior; infer_instance
  rw [centerCalEntropy_eq_prefix,←report_eq_obsEntropy]
  let X := translatedPrefixCenter P C z.1 n 0 (k:=k)
  have hb (w : Prefix k (fun i=>Fin (m i))) (j : J) : -(radius B n:ℝ)≤X w j ∧ X w j≤(radius B n:ℝ) := by
    apply abs_le.mp
    have hZ := (prefix_center_bound P C z.1 hz w j).trans (hB j)
    change |Real.exp (n+0)*matrixRead P (centerFromWord C z.1 w) j|≤_
    rw [add_zero,abs_mul,abs_of_pos (Real.exp_pos n)]
    calc
      _ ≤ Real.exp n*(B:ℝ) := mul_le_mul_of_nonneg_left hZ (Real.exp_pos n).le
      _ ≤ 2*Real.exp n*(B:ℝ) := by nlinarith only [mul_nonneg (Real.exp_pos n).le (Nat.cast_nonneg (α:=ℝ) B)]
      _ ≤ _ := radius_bound B n
  have hRel (w : Prefix k (fun i=>Fin (m i))) (j : J) :
      (centerLabel P C B n z.1 k w j).val=shiftedIndex 1 0 (X w) j := by
    have h := clipped_grid_matches (radius B n) (X w) (hb w) j
    have he : X w=(fun j=>Real.exp n*matrixRead P (centerFromWord C z.1 w) j) :=
      funext fun j=>by simp only [X,translatedPrefixCenter,add_zero]
    rw [he] at h ⊢
    simpa only [centerLabel,shiftedIndex,Pi.zero_apply,one_mul,add_zero] using h
  apply H_fibers
  intro w w'
  constructor
  · intro he
    exact funext fun j=>Subtype.ext ((hRel w j).trans ((congrFun he j).trans (hRel w' j).symm))
  · intro he
    exact funext fun j=>(hRel w j).symm.trans ((congrArg Subtype.val (congrFun he j)).trans (hRel w' j))

end MultiplicativeConvolutions.UnitPrefixCenterEntropy
