import MultiplicativeConvolutions.CanonicalStationaryPreservation
import MultiplicativeConvolutions.IntegerGridMarginal
import MultiplicativeConvolutions.IntrinsicPrefixRate

/-! Original preservation estimate for the actual intrinsic identity rate built from the canonicalized affine blocks and the actual integer-grid lower entropy dimensions of the original marginals. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalIdentityPreservation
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



def originBudget (C : ∀ i,CodingData (E i) (m i)) : ℕ := ∑ i,⌈(C i).D+|(C i).center|⌉₊

omit [∀ i,NeZero (m i)] in
theorem original_budget (i : I) : (C i).D+|(C i).center|≤originBudget C :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.single_le_sum (fun j _=>Nat.zero_le ⌈(C j).D+|(C j).center|⌉₊) (Finset.mem_univ i)))

def blockRate (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) : ℝ :=
  intrinsic (fun i=>canonicalCoding (C i) (u i) (v i) hh) (fun i=>encodedBlockMeasure h (μ i))
    (fun i=>observed (s i) (u i) (v i) hh) (fun i=>encodedSlope (h:=h) (s i))
    (fun i=>labelTime (s i) (u i) (v i) hh) (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh)) ha₀)
    (fun i y=>label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y) (fun i=>blockWeight (μ i) h) H (idMatrix I)

include hC huv in
theorem preserve_identity (hs : ∀ i j,0 < abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (hW : ∀ i j,clockDuration (s i) j≤W)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) [H.IsAddHaarMeasure] :
    (∑ i,lowerDimension (rawLaw (C i) (μ i)))≤blockRate C μ s u v hh hs ha₀ ha H+
      pricePerBlock m h/((h:ℝ)*a) := by
  let S := fun i=>canonicalCoding (C i) (u i) (v i) hh
  let G := fun i=>observed (s i) (u i) (v i) hh
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let ρ := fun i=>encodedBlockMeasure h (μ i)
  let p := fun i=>blockWeight (μ i) h
  let e := fun i=>labelTime (s i) (u i) (v i) hh
  let σ (i) (y : Letter (s i) (u i) (v i) hh) := y.val.1
  let bm := fun i j=>encodedShift (C i) (pick (u i) (v i) hh j)
  let B := originBudget C
  have hB := original_budget C
  have hq := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
  have hE (i y) : (h:ℝ)*a≤e i y := label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y
  have hP (i) : diameterBudget (idMatrix I) S i≤B := (id_budget S i).le.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hB i))
  let P : Budget (J:=I) S B := ⟨idMatrix I,hP⟩
  have hD := (intrinsic_original_rate S B ρ G sm (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq (fun i j=>block_time_min (s i) (hs i) (ha i) j) hE
    bm (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (hs i) (hW i) j) P).1
  have hc : 0≤pricePerBlock m h := by
    unfold pricePerBlock
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Finset.sum_nonneg (fun i _=>Nat.cast_nonneg _)) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) h])))
  exact rate_from_depth (fun i t=>marginalEntropy (rawLaw (C i) (μ i)) B t) _ _ hq hc
    (fun i _ hlt=>dimension_eventual_bound (rawLaw (C i) (μ i)) B (original_bound (C i) (μ i) B (hB i)) hlt) hD
    (fun t _=>stationary_preservation C μ b s hC u v huv hh hs hp ha₀ ha hW H B hB t)
end MultiplicativeConvolutions.OriginalIdentityPreservation
