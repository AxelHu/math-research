import MultiplicativeConvolutions.OriginalMainMeasurable
import MultiplicativeConvolutions.AnalyticZeroExtension
import MultiplicativeConvolutions.OriginalRegularNeighborhood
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

/-! The analytic projection theorem on an open domain with no condition on the map outside that domain. The original block-prefix cylinders give the localized density conclusion. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalAnalyticMain
open MultiplicativeConvolutions.OriginalMainMeasurable MultiplicativeConvolutions.AnalyticZeroExtension
open MultiplicativeConvolutions.OriginalRegularNeighborhood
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
include hC in
theorem analytic_main (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hk : q<Fintype.card I)
    (hRank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min q (finrank ℝ U))
    (hDim : (q:ℝ)<∑ i,lowerDimension (rawLaw (C i) (μ i))) :
    ((sourceLaw C μ).restrict Ω).map (fun y=>eucl (F y)) ≪volume ∧
    ∃ (a : ℝ) (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (h : ℕ) (hh : 1<h),
      blockConclusion C μ s h hh ha hA (fun i j=>(hs i j).1) F Ω := by
  let G:=Ω.indicator F
  obtain ⟨hm,hGa,hE⟩:=zero_extension hΩ F hF
  have hRG : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,finrank ℝ (LinearMap.range ((actual G x).toLinearMap.domRestrict U))=min q (finrank ℝ U):=by
    intro U
    obtain ⟨x,hx,he⟩:=hRank U
    refine ⟨x,hx,?_⟩
    have hd : actual G x=actual F x:=congrArg transport (hE x hx).2
    rwa [hd]
  obtain ⟨habs,a,ha,hA,h,hh,hblocks⟩:=original_main C μ b s hC hs hp hn hΩ hcΩ G hGa hm hk hRG hDim
  have heq : (fun y=>eucl (G y))=ᵐ[(sourceLaw C μ).restrict Ω](fun y=>eucl (F y)):=(ae_restrict_mem hΩ.measurableSet).mono (fun y hy=>congrArg eucl (hE y hy).1)
  refine ⟨?_,a,ha,hA,h,hh,?_⟩
  · rwa [←Measure.map_congr heq]
  · exact local_congr _ _ _ _ _ hblocks (fun w hw=>congrArg eucl (hE _ hw).1)
end MultiplicativeConvolutions.OriginalAnalyticMain
