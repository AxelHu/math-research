import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Lower semicontinuity of the canonical intrinsic rate on each bounded matrix family, with the genuine block probabilities, coding maps and Haar law. -/
noncomputable section
namespace MultiplicativeConvolutions.GenuineRateOpenness
open MultiplicativeConvolutions.GenuineTypicalBlocks MultiplicativeConvolutions.IntrinsicRetainedCalendar
open MultiplicativeConvolutions.IndependentCalendarPosterior MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.ActualFreshCalendarAverage MultiplicativeConvolutions.ClockMatrixObservations
open scoped ENNReal
open Module
open MultiplicativeConvolutions.OriginalIdentityPreservation
open MultiplicativeConvolutions.OriginalTypicalDifferential
open MultiplicativeConvolutions.CanonicalLargeBlocks
open MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CanonicalStationaryPreservation
open MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.EntropyDepthBudget
open MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open Topology
open Filter
open MultiplicativeConvolutions.OriginalFiniteDepthPreservation
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.RawPhysicalGridGap
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.HaarStateColumnBudget
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.SignedClockGroup
open MeasureTheory
open MultiplicativeConvolutions.ActualBlockPrefixCost
open MultiplicativeConvolutions.ActualBlockSmallLabelCost
open MultiplicativeConvolutions.FixedPriorMeanGap
open MultiplicativeConvolutions.FixedPosteriorMeanGap
open MultiplicativeConvolutions.IdentityMatrixBudget
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable {J : Type*} [Fintype J]
include hC in
theorem genuine_lsc {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j}) (hW : ∀ i j,clockDuration (s i) j≤W)
    (B : ℕ) : LowerSemicontinuous (fun P : Budget (J:=J) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B=>
      readoutRate C μ s u v hh hs ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) P.val) := by
  let ρ:=fun i=>encodedBlockMeasure h (μ i)
  let g:=fun i=>observed (s i) (u i) (v i) hh
  let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
  let sm:=fun i=>encodedSlope (h:=h) (s i)
  let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
  let hmin:=fun i j=>block_time_min (s i) (hs i) (ha i) (h:=h) j
  let p:=fun i=>blockWeight (μ i) h
  let e:=fun i=>labelTime (s i) (u i) (v i) hh
  let σ (i) (y : Letter (s i) (u i) (v i) hh):=y.val.1
  let bm:=fun i j=>encodedShift (C i) (pick (u i) (v i) hh j)
  let H:=canonicalHaar sm
  have hE (i y) : (h:ℝ)*a≤e i y:=label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y
  exact intrinsic_lowerSemicontinuous (J:=J) S B ρ g sm (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq hmin hE bm
    (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (hs i) (hW i) j)
end MultiplicativeConvolutions.GenuineRateOpenness
