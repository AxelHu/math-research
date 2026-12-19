import MultiplicativeConvolutions.CalendarProjectedAverage
import MultiplicativeConvolutions.CanonicalStationaryPreservation

/-! Preservation of the chosen marginal entropy sum by the actual conditional block readout, averaged on the full clock group, not a subgroup clock supplied as a hypothesis. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectedStationaryLower
open MultiplicativeConvolutions.CalendarProjectedAverage MultiplicativeConvolutions.ArmReadoutSplitting
open MultiplicativeConvolutions.OriginalRateKernelInvariant MultiplicativeConvolutions.CanonicalStationaryPreservation
open Filter
open MultiplicativeConvolutions.OriginalFiniteDepthPreservation
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.HaarStateColumnBudget
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.SignedClockGroup
open MeasureTheory
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable {J : Type*} [Fintype J]
theorem subtype_price_le (m : I→ℕ) (p : I→Prop) (h : ℕ) :
    pricePerBlock (fun i : Subtype p=>m i) h≤pricePerBlock m h:=by
  unfold pricePerBlock
  have hlog : 0≤Real.log ((h:ℝ)+1):=Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) h])
  apply add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le p) (Real.log_nonneg (by norm_num)))
  apply mul_le_mul_of_nonneg_right _ hlog
  have e:=Fintype.sum_subtype_add_sum_subtype p (fun i=>(m i:ℝ))
  linarith only [e,Finset.sum_nonneg (s:=Finset.univ) (fun i (_ : i∈Finset.univ)=>(Nat.cast_nonneg (α:=ℝ) (m (i : {i // ¬p i}))))]

include hC huv in
theorem stationary_lower (P : J→I→ℝ) (f : I→Prop) (hi : Function.Injective (matrixLinear (matrixPart P f)))
    (hs : ∀ i j,0 < abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {a W : ℝ} (h₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (hW : ∀ i j,clockDuration (s i) j≤W)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) [H.IsAddHaarMeasure]
    (B N : ℕ) (hB : ∀ i,(C i).D+|(C i).center|≤B)
    (hN : ∀ j,diameterBudget P (fun i=>canonicalCoding (C i) (u i) (v i) hh) j≤N) :
    ∃ L : ℝ,∀ t,(∑ i : Subtype f,marginalEntropy (rawLaw (C i) (μ i)) B t)≤
      steadyEntropy P (fun i=>canonicalCoding (C i) (u i) (v i) hh) N
        (fun i=>encodedBlockMeasure h (μ i)) (fun i=>observed (s i) (u i) (v i) hh)
        (fun i=>encodedSlope (h:=h) (s i)) (fun i=>blockWeight (μ i) h) H t+
        (⌈t/((h:ℝ)*a)⌉₊:ℝ)*pricePerBlock m h+L:=by
  let sm:=fun i=>encodedSlope (h:=h) (s i)
  let p:=fun i=>blockWeight (μ i) h
  let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
  let ρ:=fun i=>encodedBlockMeasure h (μ i)
  let G:=fun i=>observed (s i) (u i) (v i) hh
  have hbudget (i) : (S i).D≤(B:ℝ):=(le_add_of_nonneg_right (abs_nonneg _)).trans (hB i)
  obtain ⟨c,_,hc⟩:=average_lower P f hi S ρ G B N hbudget hN
  let D:=⌈Real.exp ((h:ℝ)*W)⌉₊
  let L:=gridOverhead (Subtype f) B+diagonalCost (Subtype f) D
  refine ⟨L+c,fun t=>?_⟩
  let K:=⌈t/((h:ℝ)*a)⌉₊
  have hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) h₀
  have ht : t≤(K:ℝ)*((h:ℝ)*a):=(div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hmax (i j) : clockDuration (sm i) j≤(h:ℝ)*W:=block_time_max (s i) (hs i) (hW i) j
  haveI : IsProbabilityMeasure (normalized sm p H):=normalized_probability sm p
    (fun i j=>(block_weight_positive (μ i) (hp i) j).le) (fun i=>block_weight_sum (μ i) h) hq
    (fun i j=>block_time_min (s i) (hs i) (ha i) j) hmax H
  rw [add_assoc]
  apply statewise_to_stationary _ _ _ _ _ sm p H ((h:ℝ)*W) hmax
  intro z hz hz'
  have h₁:=marginal_to_canonical (fun i : Subtype f=>C i) (fun i=>μ i.val)
    (fun i=>b i.val) (fun i=>s i.val) (fun i=>hC i.val) (fun i=>u i.val) (fun i=>v i.val) (fun i=>huv i.val)
    hh (fun i=>hs i.val) (fun i=>ha i.val) K t ht (fun i=>z i.val) (fun i=>hz i.val) D (fun i=>hz' i.val) B (fun i=>hB i.val)
  have h₂:=hc t z hz
  have h₃:=mul_le_mul_of_nonneg_left (subtype_price_le m f h) (Nat.cast_nonneg (α:=ℝ) K)
  change _≤averageEntropy P S N ρ G t z+((K:ℝ)*pricePerBlock m h+(L+c))
  change _≤averageEntropy (idMatrix (Subtype f)) (fun i=>S i.val) B (fun i=>ρ i.val) (fun i=>G i.val) t (fun i=>z i.val)+(K:ℝ)*pricePerBlock (fun i : Subtype f=>m i) h+L at h₁
  linarith only [h₁,h₂,h₃]
end MultiplicativeConvolutions.ProjectedStationaryLower
