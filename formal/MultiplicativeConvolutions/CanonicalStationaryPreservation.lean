import MultiplicativeConvolutions.OriginalFiniteDepthPreservation
import MultiplicativeConvolutions.OriginalGridEntropy
import MultiplicativeConvolutions.RawPhysicalGridGap
import MultiplicativeConvolutions.CanonicalRateParameters
import MultiplicativeConvolutions.HaarStateColumnBudget

/-! The uniform physical-state inequality yields the genuine original marginal entropy sum, averaged against the normalized stationary measure of the actual canonical block clocks. -/
noncomputable section
namespace MultiplicativeConvolutions.CanonicalStationaryPreservation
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


def diagonalCost (I : Type*) [Fintype I] (D : ℕ) := Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ)

include hC huv in
theorem marginal_to_canonical (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*((h:ℝ)*a)) (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1)
    (D : ℕ) (hD : ∀ i,1≤(D:ℝ)*|(v₀ i).2|) (B : ℕ) (hB : ∀ i,(C i).D+|(C i).center|≤B) :
    (∑ i,marginalEntropy (rawLaw (C i) (μ i)) B t)≤
      averageEntropy (idMatrix I) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B
        (fun i=>encodedBlockMeasure h (μ i)) (fun i=>observed (s i) (u i) (v i) hh) t v₀+
        (K:ℝ)*pricePerBlock m h+(gridOverhead I B+diagonalCost I D) := by
  let S := fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
  let Q := Measure.infinitePi (fun p : I×ℕ=>encodedBlockMeasure h (μ p.1))
  have h₁ := true_product_grid C μ (zero_lt_one.trans hh) B t
  have h₂ := raw_to_physical S Q v₀ D hv hD B hB t
  have h₃ := physical_preservation C μ b s hC u v huv hh hs ha K t ht v₀ hv B
    (fun i=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hB i))
  rw [←h₁]
  exact h₂.trans ((add_le_add h₃ le_rfl).trans_eq (by unfold diagonalCost;ring))

include hC huv in
theorem stationary_preservation (hs : ∀ i j,0 < abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {a W : ℝ} (h₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (hW : ∀ i j,clockDuration (s i) j≤W)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) [H.IsAddHaarMeasure]
    (B : ℕ) (hB : ∀ i,(C i).D+|(C i).center|≤B) (t : ℝ) :
    (∑ i,marginalEntropy (rawLaw (C i) (μ i)) B t)≤
      steadyEntropy (idMatrix I) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B
        (fun i=>encodedBlockMeasure h (μ i)) (fun i=>observed (s i) (u i) (v i) hh)
        (fun i=>encodedSlope (h:=h) (s i)) (fun i=>blockWeight (μ i) h) H t+
        (⌈t/((h:ℝ)*a)⌉₊:ℝ)*pricePerBlock m h+(gridOverhead I B+diagonalCost I ⌈Real.exp ((h:ℝ)*W)⌉₊) := by
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let p := fun i=>blockWeight (μ i) h
  have hq := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) h₀
  have ht : t≤(⌈t/((h:ℝ)*a)⌉₊:ℝ)*((h:ℝ)*a) := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hmax (i j) : clockDuration (sm i) j≤(h:ℝ)*W := block_time_max (s i) (hs i) (hW i) j
  haveI : IsProbabilityMeasure (normalized sm p H) := normalized_probability sm p
    (fun i j=>(block_weight_positive (μ i) (hp i) j).le) (fun i=>block_weight_sum (μ i) h) hq
    (fun i j=>block_time_min (s i) (hs i) (ha i) j) hmax H
  rw [add_assoc]
  apply statewise_to_stationary _ _ _ _ _ sm p H ((h:ℝ)*W) hmax
  intro c hc hc'
  rw [←add_assoc]
  exact marginal_to_canonical C μ b s hC u v huv hh hs ha _ t ht c hc _ hc' B hB
end MultiplicativeConvolutions.CanonicalStationaryPreservation
