import MultiplicativeConvolutions.ActualBlockPrefixCost
import MultiplicativeConvolutions.ActualBlockSmallLabelCost
import MultiplicativeConvolutions.FixedPriorMeanGap
import MultiplicativeConvolutions.FixedPosteriorMeanGap
import MultiplicativeConvolutions.IdentityMatrixBudget

/-! At any fixed physical state the real raw block model loses at most
K times its polynomial log label cost plus a uniform bounded grid term
when replaced by the full (infinite-calendar) canonical conditional law.
All K coordinates on each arm are actual whole h-blocks. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalFiniteDepthPreservation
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

def pricePerBlock (m : I→ℕ) (h : ℕ) := (Fintype.card I:ℝ)*Real.log 4+(∑ i,(m i:ℝ))*Real.log ((h:ℝ)+1)
def gridOverhead (I : Type*) [Fintype I] (B : ℕ) :=
    2*Real.log ((2*(B+1)+1)^(Fintype.card I):ℕ)+Real.log (5^(Fintype.card I):ℕ)

set_option maxHeartbeats 1500000 in
include hC huv in
theorem physical_preservation (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*((h:ℝ)*a)) (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1)
    (B : ℕ) (hB : ∀ i,(C i).D≤B) :
    let ρ := fun i=>encodedBlockMeasure h (μ i)
    let G := fun i=>observed (s i) (u i) (v i) hh
    let S := fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
    let S' := fun i=>canonicalCoding (C i) (u i) (v i) hh
    let Q := Measure.infinitePi (fun p : I×ℕ=>ρ p.1)
    obsEntropy Q (fun x=>floorWord (radius B t) (fun i=>Real.exp t*obs (idMatrix I) S v₀ x i))≤
      averageEntropy (idMatrix I) S' B ρ G t v₀+(K:ℝ)*pricePerBlock m h+gridOverhead I B := by
  intro ρ G S S' Q
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let bm := fun i=>encodedShift (h:=h) (C i)
  let bm' := fun i j=>bm i (pick (u i) (v i) hh j)
  letI (i : I) : IsProbabilityMeasure (ρ i) := inferInstanceAs (IsProbabilityMeasure (encodedBlockMeasure h (μ i)))
  have hpos (i j) : 0<abs (sm i j) := blockSlope_ne_zero (s i) (hs i) (decode j)
  have hmin (i j) : (h:ℝ)*a≤clockDuration (sm i) j := block_clock_lower (s i) (hs i) (ha i) (decode j)
  have hP (i) : diameterBudget (idMatrix I) S i≤B := (id_budget S i).le.trans (hB i)
  have hP' (i) : diameterBudget (idMatrix I) S' i≤B := (id_budget S' i).le.trans (hB i)
  have hRaw := prior_mean_gap S ρ bm sm
    (fun i j z=>blocked_map_affine (C i) (b i) (s i) (hC i) (zero_lt_one.trans hh) j z)
    hpos hmin K t ht v₀ hv B hB hP
  have hCan := posterior_mean_gap S' ρ G bm' sm
    (fun i j z=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j z)
    hpos hmin K t ht v₀ hv B hB hP'
  have hFin := original_block_center_cost C μ b s hC u v huv hh K v₀ (Real.exp t) (Real.exp_pos _)
  have hPrice := MultiplicativeConvolutions.ActualBlockSmallLabelCost.price s u v hh K
  dsimp only [gridOverhead,pricePerBlock]
  linarith only [hRaw,hCan,hFin,hPrice]
end MultiplicativeConvolutions.OriginalFiniteDepthPreservation
