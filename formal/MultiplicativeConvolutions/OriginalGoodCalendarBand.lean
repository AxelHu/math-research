import MultiplicativeConvolutions.GenuineRetainedBlocks
import MultiplicativeConvolutions.ActualRetainedReadout
import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Glue Sections 4 and 5 using the same genuine original systems, their selected nonzero spare translations, actual block probabilities and the actual canonical intrinsic rate on the Frechet differential. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalGoodCalendarBand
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
include hC in
theorem original_piece {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j}) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (B : ℕ) (Kp : Set (Budget (J:=Fin q) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B))
    (hKp : IsCompact Kp) (ε : ℝ) (hβ : 0≤(q:ℝ)-ε)
    (hhigh : ∀ P∈Kp,(q:ℝ)-ε < readoutRate C μ s u v hh hs ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) P.val)
    (K : Set (I→ℝ)) (F : (I→ℝ)→Fin q→ℝ) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let g:=fun i=>observed (s i) (u i) (v i) hh
    let S:=fun i=>canonicalCoding (C i) (u i) (v i) hh
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
    let hmin:=fun i j=>block_time_min (s i) (hs i) (ha i) (h:=h) j
    let κ:=productPosterior (fun p : I×ℕ=>ρ p.1) (fun p=>g p.1)
    ∃ A c H : ℝ,0<A ∧ 0<c ∧ 0≤H ∧ ∀ (x : I→ℝ),x∈K→∀ P∈Kp,differentialMatrix F x=P.val →
    ∀ (w : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) {t N τ : ℝ},0≤t→0<N→0<τ→1≤N*τ→
    let R:=N*τ
    let z:=advance sm hq hmin t (origin I) w
    ∃ G : Set (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i)))),
      MeasurableSet G ∧ (∫⁻ cal,κ cal {y | (cal,y)∉G} ∂calLaw ρ g).toReal≤A*R^(-c) ∧
      ∀ (ω : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) (center : EuclideanSpace ℝ (Fin q)) (δ : ℝ),
      (x,ω)∉bad b s u v hh ((h:ℝ)*W) K F (lower q*R) (upper q*R) (R^(-δ)) z →
      let cal:=calendarPath g ω
      let ret:=(κ cal).restrict {y | (cal,y)∈G}
      let μg:=ret.map (obs P.val S z)
      let ν:=(Measure.pi (fun _ : I=>law fair)).map (projected b s u v hh a P.val z cal)
      let out:=affineLaw (convolveLaw (μg.map eucl) ν) center τ
      (∫ y,‖smoothLaw out (scaledBand N (baseBand (EuclideanSpace ℝ (Fin q)))) y‖) ≤
        H*R^(-δ+ε/2)+R⁻¹*(∫ y,‖y‖*‖baseBand (EuclideanSpace ℝ (Fin q)) y‖) := by
  intro ρ g S sm hq hmin κ
  obtain ⟨A,c,hA,hc,hG⟩:=original_retained C μ b s hC u v hh ha₀ ha hs hp hW B Kp hKp _ hβ hhigh
  obtain ⟨H,hH,hpiece⟩:=good_piece C b s u v hh ha₀ hs ha (Subtype.val '' Kp) (hKp.image continuous_subtype_val) F K
  refine ⟨A,c,H,hA,hc,hH,?_⟩
  intro x hx P hP he w t N τ ht hN hτ hR R z
  have hz : valid ((h:ℝ)*W) z:=allowed_valid sm t ((h:ℝ)*a) _ (actual_allowed sm
    (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j)) hq hmin (mul_nonneg (Nat.cast_nonneg _) hW₀)
    (fun i j=>block_time_max (s i) (hs i) (hW i) j) t ht w)
  obtain ⟨G,hM,hbad,hball⟩:=hG hR ht w P hP
  refine ⟨G,hM,hbad,?_⟩
  intro ω center δ hgood cal ret μg ν out
  have hmass : ret Set.univ≤1 := (Measure.restrict_le_self (μ:=κ cal) (s:={y | (cal,y)∈G}) Set.univ).trans_eq measure_univ
  have hh₁:=hpiece x hx ⟨P,hP,he.symm⟩ z hz ω ret hmass center (ε:=ε) hN hτ hgood
  rw [he] at hh₁
  exact hh₁ (hball cal)
end MultiplicativeConvolutions.OriginalGoodCalendarBand
