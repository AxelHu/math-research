import MultiplicativeConvolutions.CalendarAffineBand
import MultiplicativeConvolutions.GenuineRetainedBlocks
import MultiplicativeConvolutions.ActualRetainedReadout
import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Glue Sections 4 and 5 using the same genuine original systems, their selected nonzero spare translations, actual block probabilities and the actual canonical intrinsic rate on the Frechet differential. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalAffineBandEstimate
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
include hC huv in
theorem original_affine_band {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j}) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (B : ℕ) (Kp : Set (Budget (J:=Fin q) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B))
    (hKp : IsCompact Kp) (ε : ℝ) (hβ : 0≤(q:ℝ)-ε)
    (hhigh : ∀ P∈Kp,(q:ℝ)-ε < readoutRate C μ s u v hh hs ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) P.val)
    (K : Set (I→ℝ)) (F : (I→ℝ)→Fin q→ℝ) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
    let hmin:=fun i j=>block_time_min (s i) (hs i) (ha i) (h:=h) j
    ∃ A c H : ℝ,0<A ∧ 0<c ∧ 0≤H ∧ ∀ (x : I→ℝ),x∈K→∀ P∈Kp,differentialMatrix F x=P.val →
    ∀ (w : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) {t N τ : ℝ},0≤t→0<N→0<τ→1≤N*τ→
    let R:=N*τ
    let z:=advance sm hq hmin t (origin I) w
    ∀ (center : EuclideanSpace ℝ (Fin q)) (δ : ℝ),
    let Bad:={ω | (x,ω)∈bad b s u v hh ((h:ℝ)*W) K F (lower q*R) (upper q*R) (R^(-δ)) z}
    MeasurableSet Bad →
    let ψ:=baseBand (EuclideanSpace ℝ (Fin q))
    bandNorm ((sourceLaw C μ).map (linearized C u v hh P.val z center τ)) (scaledBand N ψ) ≤
      H*R^(-δ+ε/2)+R⁻¹*(∫ y,‖y‖*‖ψ y‖)+(∫ y,‖ψ y‖)*(A*R^(-c))+(∫ y,‖ψ y‖)*(pathLaw ρ).real Bad := by
  intro ρ sm hq hmin
  obtain ⟨A,c,H,hA,hc,hH,hpiece⟩:=original_piece C μ b s hC u v hh ha₀ ha hs hp hW₀ hW B Kp hKp ε hβ hhigh K F
  refine ⟨A,c,H,hA,hc,hH,?_⟩
  intro x hx P hP he w t N τ ht hN hτ hR R z center δ Bad hBad ψ
  obtain ⟨G,hG,hD,hgood⟩:=hpiece x hx P hP he w ht hN hτ hR
  have hR₀ : 0<R:=mul_pos hN hτ
  have hT : 0≤∫ y,‖y‖*‖ψ y‖:=integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hb:=average_fresh C b s u v hh μ hC hs ha₀ ha huv P.val z center τ (scaledBand_continuous ψ)
    (scaledBand_integrable hN ψ) (scaledBand_bounded hN ψ)
    (add_nonneg (mul_nonneg hH (Real.rpow_nonneg hR₀.le _)) (mul_nonneg (inv_nonneg.mpr hR₀.le) hT))
    G hG hD Bad hBad (fun ω hω=>hgood ω center δ hω)
  rwa [scaledBand_l1 hN ψ] at hb
end MultiplicativeConvolutions.OriginalAffineBandEstimate
