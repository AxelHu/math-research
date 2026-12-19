import MultiplicativeConvolutions.OriginalIdentityPreservation
import MultiplicativeConvolutions.SpareFixedPointExchange

/-! Choosing the original block length for the typical-differential theorem. The price tends to zero with the original systems fixed, before choosing the block model. -/
noncomputable section
namespace MultiplicativeConvolutions.CanonicalLargeBlocks
open MultiplicativeConvolutions.OriginalIdentityPreservation
open MultiplicativeConvolutions.SpareFixedPointExchange
open MultiplicativeConvolutions.SourceClockBounds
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




omit [∀ i,NeZero (m i)] in
theorem vanishing_block_cost (m : I→ℕ) (a : ℝ) :
    Tendsto (fun h : ℕ=>pricePerBlock m h/((h:ℝ)*a)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun h : ℕ=>Real.log (h:ℝ)/(h:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hdelta : Tendsto (fun h : ℕ=>(Real.log ((h:ℝ)+1)-Real.log (h:ℝ))/(h:ℝ)) atTop (𝓝 0) :=
    Real.tendsto_log_nat_add_one_sub_log.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun h : ℕ=>Real.log ((h:ℝ)+1)/(h:ℝ)) atTop (𝓝 0) := by
    have hh := hdelta.add hlog
    rw [add_zero] at hh
    exact hh.congr (fun _=>by ring)
  have h₀ : Tendsto (fun h : ℕ=>((Fintype.card I:ℝ)*Real.log 4)/(h:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (h₀.add (hl.const_mul (∑ i,(m i:ℝ)))).div_const a
  rw [mul_zero,add_zero,zero_div] at hh
  exact hh.congr (fun _=>by dsimp [pricePerBlock];ring)

include hC in
theorem choose_genuine_blocks (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hX : ∀ i,∃ w w',(C i).code w≠(C i).code w')
    {r : ℝ} (hr : r<∑ i,lowerDimension (rawLaw (C i) (μ i))) :
    ∃ (a : ℝ) (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
      (u v : ∀ i,Fin (m i)),(∀ i,pairGap (b i) (s i) (u i) (v i)≠0) ∧
      ∀ᶠ h : ℕ in atTop,∃ hh : 1<h,r<blockRate C μ s u v hh (fun i j=>(hs i j).1) ha₀ ha
        (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) := by
  obtain ⟨a,W,ha₀,_,ha,hW⟩ := bounds s hs
  have hpair (i : I) : ∃ u v : Fin (m i),b i u+s i u*b i v≠b i v+s i v*b i u := by
    obtain ⟨w,w',hne⟩ := hX i
    obtain ⟨x,y,_,h⟩ := two_letters_with_distinct_reversal (C i) (b i) (s i) (hC i)
      (fun j hj=>by have hc := (hs i j).2;rw [hj,abs_one] at hc;exact (lt_irrefl _ hc)) w w' hne
    exact ⟨x,y,h⟩
  choose u v hne using hpair
  have hd (i : I) : u i≠v i := fun he=>hne i (by rw [he])
  refine ⟨a,ha₀,ha,u,v,fun i=>sub_ne_zero.mpr (hne i).symm,?_⟩
  have hlim := vanishing_block_cost m a
  filter_upwards [(tendsto_order.mp hlim).2 ((∑ i,lowerDimension (rawLaw (C i) (μ i)))-r) (sub_pos.mpr hr),
    eventually_gt_atTop 1] with h hsmall hh
  refine ⟨hh,?_⟩
  have hpres := preserve_identity C μ b s hC u v hd hh (fun i j=>(hs i j).1) hp ha₀ ha hW
    (canonicalHaar (fun i=>encodedSlope (h:=h) (s i)))
  linarith only [hpres,hsmall]
end MultiplicativeConvolutions.CanonicalLargeBlocks
