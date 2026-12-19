import MultiplicativeConvolutions.RawPrefixReadout
import MultiplicativeConvolutions.CalendarMiddleGeometry

/-! Relate the actual affine intercept (the word map at zero, not at the coding center) to the centered prefix on the support of its conditional law. -/
noncomputable section
namespace MultiplicativeConvolutions.AffineInterceptGrid
open MeasureTheory Set
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportRegularity
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CalendarMiddleGeometry
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.ReportListComparison
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)


def affineRead (v : State I) (n : ℝ) {k : I→ℕ} (w : Prefix k (fun i=>Fin (m i))) (j : J) : ℝ :=
  Real.exp n*matrixRead P (fun i=>(v i).2*wordMap (C i).S (k i) (extendCutWord w i) 0) j

def affineRaw (v : State I) (cal : Flat V) (k : I→ℕ) (n a : ℝ) (u : J→ℝ) : ℝ :=
  H (stoppedPrefixWeight μ g k cal) (fun w=>shiftedIndex a u (affineRead P C v n w))

theorem H_eq_on_support {A W : Type*} [Fintype W] (p : W→ℝ) (f g : W→A)
    (hh : ∀ w,p w≠0→f w=g w) : H p f=H p g := by
  have hm (a : A) : mass p f a=mass p g a := by
    simp only [mass,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : p w=0
    · simp [h]
    · rw [hh w h]
  unfold H
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : p w=0
  · simp [h]
  · rw [hh w h,hm]

theorem affine_center_grid_close (s b : ∀ i,Fin (m i)→ℝ) (σ : ∀ i,V i→ℝ)
    (hs : ∀ i j,s i j=σ i (g i j)) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (v : State I) (cal : Flat V) (hc : supportedCalendar μ g cal) (k : I→ℕ) (n a : ℝ)
    (ha : 0<a) (u : J→ℝ) :
    |affineRaw P C μ g v cal k n a u-raw P C μ g v cal k n a u|≤Real.log (5^(Fintype.card J):ℕ) := by
  let p := stoppedPrefixWeight μ g k cal
  let corr (i : I) := (v i).2*((1-∏ j∈Finset.range (k i),σ i (cal (i,j)))*(C i).center)
  let t (j : J) := Real.exp n*matrixRead P corr j
  let U (j : J) := u j+a*t j
  let X := translatedPrefixCenter P C v n 0 (k:=k)
  have hbase (w : Prefix k (fun i=>Fin (m i))) (hw : p w≠0) (i : I) :
      (v i).2*wordMap (C i).S (k i) (extendCutWord w i) 0=centerFromWord C v w i+corr i := by
    have h := prefix_affine (C i) (b i) (s i) (hMaps i) (extendCutWord w i) (k i) (C i).center 0
    rw [signedSlope_eq_of_matches g s σ hs cal k w (positive_stoppedPrefix_matches μ g cal hc w hw) i] at h
    unfold centerFromWord
    rw [h]
    dsimp only [corr]
    ring
  have hgrid (w : Prefix k (fun i=>Fin (m i))) (hw : p w≠0) :
      shiftedIndex a u (affineRead P C v n w)=shiftedIndex a U (X w) := by
    funext j
    apply congrArg Int.floor
    have he : affineRead P C v n w j=X w j+t j := by
      unfold affineRead X t translatedPrefixCenter matrixRead
      simp only [add_zero,hbase w hw,mul_add,Finset.sum_add_distrib]
    dsimp only [U]
    rw [he]
    ring
  have he := H_eq_on_support p _ _ hgrid
  change |H p _-H p _|≤_
  rw [he]
  have h₀ := grid_comparison p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal) X U u a a ha.le ha le_rfl
  have h₁ := grid_comparison p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal) X u U a a ha.le ha le_rfl
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₀],by linarith only [h₁]⟩

end MultiplicativeConvolutions.AffineInterceptGrid
