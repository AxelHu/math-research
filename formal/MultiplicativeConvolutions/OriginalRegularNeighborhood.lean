import MultiplicativeConvolutions.OriginalCylinderDensity
import MultiplicativeConvolutions.GenuineRateOpenness
import MultiplicativeConvolutions.CompactReadoutNeighborhood
import MultiplicativeConvolutions.OriginalFullRankLocus
import MultiplicativeConvolutions.OriginalDensityCover
import MultiplicativeConvolutions.CubicDyadicScales
import MultiplicativeConvolutions.OriginalNonlinearBandEstimate
import MultiplicativeConvolutions.OriginalAffineBandEstimate
import MultiplicativeConvolutions.TrueNonlinearCylinderBand
import MultiplicativeConvolutions.CalendarAffineBand
import MultiplicativeConvolutions.GenuineRetainedBlocks
import MultiplicativeConvolutions.ActualRetainedReadout
import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Every full-rank point with typical differential entropy has a physical open neighborhood on which all contained original cylinders have a genuine L^(1+eta) output density. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalRegularNeighborhood
open Metric Topology
open MultiplicativeConvolutions.OriginalCylinderDensity MultiplicativeConvolutions.OriginalFullRankLocus MultiplicativeConvolutions.ProperRankHyperplanes
open MultiplicativeConvolutions.GenuineRateOpenness MultiplicativeConvolutions.CompactReadoutNeighborhood MultiplicativeConvolutions.OriginalDensityCover
open MultiplicativeConvolutions.OriginalNonlinearBandEstimate MultiplicativeConvolutions.CubicDyadicScales
open MultiplicativeConvolutions.ActualCylinderFourierException
open Matrix
open scoped Matrix
open MultiplicativeConvolutions.OriginalAffineBandEstimate MultiplicativeConvolutions.TrueNonlinearCylinderBand
open MultiplicativeConvolutions.ActualTaylorReadout MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.RepresentativeDiscard
open MultiplicativeConvolutions.ReachedBadMeasurability MultiplicativeConvolutions.OriginalLocalCylinderPartition MultiplicativeConvolutions.RootRepresentativeDistance
open MultiplicativeConvolutions.OriginalGoodCalendarBand MultiplicativeConvolutions.ActualAffineMixture
open MultiplicativeConvolutions.CalendarAffineBand MultiplicativeConvolutions.MarkovBandNorm MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.ScaledBandTaylor
open MultiplicativeConvolutions.GenuineRetainedBlocks MultiplicativeConvolutions.ActualRetainedReadout
open MultiplicativeConvolutions.CanonicalSpareDecay MultiplicativeConvolutions.GenuineNoiseFourier MultiplicativeConvolutions.OutsideActualNoise
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.MeasureLawFourier MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.MeasureBandConvolution MultiplicativeConvolutions.DyadicSchwartzCutoff MultiplicativeConvolutions.CoordinateBallEnergy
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

variable [DecidableEq I] {q : ℕ} [NeZero q]
variable [Nonempty I]
include hC huv in
theorem neighborhood (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial) (hgap : ∀ i,pairGap (b i) (s i) (u i) (v i)≠0)
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F) (hk : q<Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min q (finrank ℝ U)) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
    let hmin:=fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (hA i) (h:=h) j
    let Src:=fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
    let D:=readoutRate (J:=Fin q) C μ s u v hh (fun i j=>(hs i j).1) ha hA (canonicalHaar sm)
    ∀ x∈full F Ω,D (differentialMatrix F x)=q →
    ∃ U : Set (I→ℝ),IsOpen U ∧ x∈U ∧ U⊆Ω ∧ ∀ (n : ℕ) (w : Path (fun i=>Fintype.card (Fin h→Fin (m i)))),
    let A:={y | key sm hq hmin n y=key sm hq hmin n w}
    (∀ y∈A,point Src y∈U) → hasDensity ((condition (pathLaw ρ) A).map (fun y=>eucl (F (point Src y)))) := by
  intro ρ sm hq hmin Src D x hx hxD
  obtain ⟨d,hd,hd₀⟩:=Metric.nhds_basis_closedBall.mem_iff.mp ((full_open F hΩ hF).mem_nhds hx)
  let K:=closedBall x d
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hKΩ : K⊆Ω:=fun y hy=>(hd₀ hy).1
  have hfull:∀ y∈K,LinearIndependent ℝ (differentialMatrix F y).row:=fun y hy=>(hd₀ hy).2
  obtain ⟨δ,hδ,hden⟩:=localized_density C μ b s hC u v huv hh hs hp hn hgap ha hA hW₀ hW hΩ hcΩ hK hKΩ F hF hf
    (fun w _=>perpendicular_rank F hk hRank w) hfull
  let ε:=min (δ/2) ((q:ℝ)/2)
  have hqpos : 0<(q:ℝ):=Nat.cast_pos.mpr (NeZero.pos q)
  have he₀ : 0<ε:=lt_min (half_pos hδ) (half_pos hqpos)
  have heδ : ε<δ:=(min_le_left _ _).trans_lt (half_lt_self hδ)
  have hβ : 0≤(q:ℝ)-ε:=sub_nonneg.mpr ((min_le_right _ _).trans (half_le_self hqpos.le))
  have hcont : ContinuousOn (differentialMatrix F) K:=continuousOn_pi.mpr (fun j=>continuousOn_pi.mpr
    (fun i=>(differentialMatrix_analytic hF j i).continuousOn.mono hKΩ))
  obtain ⟨U,B,T,hU,hxU,hUK,hT,hHigh,hDer⟩:=local_family (fun i=>canonicalCoding (C i) (u i) (v i) hh)
    _ hK hcont (ball_subset_interior_closedBall (mem_ball_self hd)) D (β:=(q:ℝ)-ε) (by rw [hxD];linarith)
    (genuine_lsc C μ b s hC u v hh ha hA (fun i j=>(hs i j).1) hp hW)
  refine ⟨U,hU,hxU,hUK.trans hKΩ,?_⟩
  intro n w A hAw
  exact hden ε heδ hβ B T hT hHigh n w (fun y hy=>⟨hUK (hAw y hy),hDer _ (hAw y hy)⟩)
end MultiplicativeConvolutions.OriginalRegularNeighborhood
