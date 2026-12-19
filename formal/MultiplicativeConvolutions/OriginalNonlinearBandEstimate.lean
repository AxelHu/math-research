import MultiplicativeConvolutions.OriginalAffineBandEstimate
import MultiplicativeConvolutions.TrueNonlinearCylinderBand
import MultiplicativeConvolutions.CalendarAffineBand
import MultiplicativeConvolutions.GenuineRetainedBlocks
import MultiplicativeConvolutions.ActualRetainedReadout
import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.IntrinsicRetainedCalendar
import MultiplicativeConvolutions.CanonicalLargeBlocks
import MultiplicativeConvolutions.OriginalTypicalDifferential

/-! Glue Sections 4 and 5 using the same genuine original systems, their selected nonzero spare translations, actual block probabilities and the actual canonical intrinsic rate on the Frechet differential. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalNonlinearBandEstimate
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
include hC huv in
theorem original_nonlinear_band {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j}) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (B : ℕ) (Kp : Set (Budget (J:=Fin q) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B))
    (hKp : IsCompact Kp) (ε : ℝ) (hβ : 0≤(q:ℝ)-ε)
    (hhigh : ∀ P∈Kp,(q:ℝ)-ε < readoutRate C μ s u v hh hs ha₀ ha (canonicalHaar (fun i=>encodedSlope (h:=h) (s i))) P.val)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K⊆Ω) (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
    let hmin:=fun i j=>block_time_min (s i) (hs i) (ha i) (h:=h) j
    let Src:=fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
    let ψ:=baseBand (EuclideanSpace ℝ (Fin q))
    ∃ A c H r M : ℝ,0<A ∧ 0<c ∧ 0≤H ∧ 0<r ∧ 0≤M ∧ ∀ (t₀ : ℝ) (w₀ : Path (fun i=>Fintype.card (Fin h→Fin (m i)))),
    let U:={w | key sm hq hmin t₀ w=key sm hq hmin t₀ w₀}
    let P:=condition (pathLaw ρ) U
    (∀ w∈U,point Src w∈K ∧ ∃ V∈Kp,differentialMatrix F (point Src w)=V.val) →
    ∀ {t N : ℝ},0≤t→t₀≤t→0<N→1≤N*Real.exp (-t)→Real.exp (-t)*diameter Src≤r →
    ∀ δ : ℝ,let τ:=Real.exp (-t)
    let R:=N*τ
    let Bad:={p | (point Src p.1,p.2)∈bad b s u v hh ((h:ℝ)*W) K F (lower q*R) (upper q*R) (R^(-δ)) (advance sm hq hmin t (origin I) p.1)}
    bandNorm (P.map (fun w=>eucl (F (point Src w)))) (scaledBand N ψ) ≤
      H*R^(-δ+ε/2)+R⁻¹*(∫ y,‖y‖*‖ψ y‖)+(∫ y,‖ψ y‖)*(A*R^(-c))+(∫ y,‖ψ y‖)*(P.prod (pathLaw ρ)).real Bad+M*(N*τ^2) := by
  intro ρ sm hq hmin Src ψ
  let sh:=fun i=>encodedShift (h:=h) (C i)
  have he (i) j z : ((Src i).S j).map z=sh i j+sm i j*z:=blocked_map_affine (C i) (b i) (s i) (hC i) (zero_lt_one.trans hh) j z
  have hs' (i) j : 0<abs (sm i j):=blockSlope_ne_zero (s i) (hs i) (decode j)
  have hp' (i) j : 0<ρ i {j}:=(ENNReal.toReal_pos_iff.mp (block_weight_positive (μ i) (hp i) j)).1
  haveI : IsProbabilityMeasure (pathLaw ρ):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (ρ i))))
  have hsrc : sourceLaw Src ρ=sourceLaw C μ:=by unfold sourceLaw;rw [funext (fun i=>blocked_rawLaw (C i) (zero_lt_one.trans hh) (μ i))]
  obtain ⟨A,c,H,hA,hc,hH,hα⟩:=original_affine_band C μ b s hC u v huv hh ha₀ ha hs hp hW₀ hW B Kp hKp ε hβ hhigh K F
  obtain ⟨r,M,hr,hM,hNL⟩:=actual_nonlinear Src ρ sh sm he hq hmin hs' hp' hΩ hK hKΩ F hF hf ψ (pathLaw ρ)
  refine ⟨A,c,H,r,M,hA,hc,hH,hr,hM,?_⟩
  intro t₀ w₀ U P hUK t N ht ht₀ hN hR hsmall δ τ R Bad
  let B₀:=bad b s u v hh ((h:ℝ)*W) K F (lower q*R) (upper q*R) (R^(-δ))
  have hm z : MeasurableSet (B₀ z):=actual_bad_measurable b s u v hh hs ha₀ ha hΩ hK.isClosed hKΩ F hF _ _ _ _ z
  have hbad : MeasurableSet Bad:=root_select Src sm hs' hq hmin (mul_nonneg (Nat.cast_nonneg _) hW₀)
    (fun i j=>block_time_max (s i) (hs i) (hW i) j) B₀ hm t ht
  apply hNL t₀ w₀ (fun w hw=>(hUK w hw).1) ht₀ hN hsmall Bad hbad
  intro w hw
  obtain ⟨hx,V,hV,heq⟩:=hUK w hw
  let x:=point Src w
  let z:=advance sm hq hmin t (origin I) w
  let d:=fun i=>(canonicalCoding (C i) (u i) (v i) hh).center
  let center:=approx F x (rootAffine Src sm hq hmin t w d)
  have hfuns : (fun y=>approx F (point Src w) (rootAffine Src sm hq hmin t w y))=
      linearized C u v hh V.val z center τ:=by
    funext y
    rw [actual_centered Src sm hq hmin C u v hh F t w (point Src w) y,heq]
  rw [hsrc,hfuns]
  exact hα x hx V hV heq w ht hN (Real.exp_pos _) hR center δ (measurable_prodMk_left (hm z))
end MultiplicativeConvolutions.OriginalNonlinearBandEstimate
