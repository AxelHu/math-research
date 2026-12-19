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

/-! The local result of Section 6 for an actual normalized physical cylinder. The Fourier exponent is chosen before epsilon and the high-rate compact family. All four errors yield a true polynomial dyadic saving and an L^(1+eta) Radon–Nikodym density. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCylinderDensity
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
theorem localized_density (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial) (hgap : ∀ i,pairGap (b i) (s i) (u i) (v i)≠0)
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0<W) (hW : ∀ i j,clockDuration (s i) j≤W)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F)
    (hrank : ∀ w : I→ℝ,‖w‖=1 → ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x,w ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y)
    (hFull : ∀ x∈K,LinearIndependent ℝ (differentialMatrix F x).row) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let sm:=fun i=>encodedSlope (h:=h) (s i)
    let hq:=mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha
    let hmin:=fun i j=>block_time_min (s i) (fun j=>(hs i j).1) (hA i) (h:=h) j
    let Src:=fun i=>blockedCoding (C i) (zero_lt_one.trans hh)
    ∃ δ : ℝ,0<δ ∧ ∀ ε : ℝ,ε<δ → 0≤(q:ℝ)-ε → ∀ B,
    ∀ Kp : Set (Budget (J:=Fin q) (fun i=>canonicalCoding (C i) (u i) (v i) hh) B),IsCompact Kp →
    (∀ P∈Kp,(q:ℝ)-ε < readoutRate C μ s u v hh (fun i j=>(hs i j).1) ha hA (canonicalHaar sm) P.val) →
    ∀ (t₀ : ℝ) (w₀ : Path (fun i=>Fintype.card (Fin h→Fin (m i)))),
    let U:={w | key sm hq hmin t₀ w=key sm hq hmin t₀ w₀}
    (∀ w∈U,point Src w∈K ∧ ∃ V∈Kp,differentialMatrix F (point Src w)=V.val) →
    let θ:=(condition (pathLaw ρ) U).map (fun w=>eucl (F (point Src w)))
    θ≪volume ∧ ∃ η : ℝ,0<η ∧ MemLp (fun y=>(θ.rnDeriv volume y).toReal) (ENNReal.ofReal (1+η)) volume := by
  intro ρ sm hq hmin Src
  obtain ⟨δ,c₁,L,hδ,hc₁,hL,hfour⟩:=conditioned_fourier_power C μ b s hC u v hh hs hp hn hgap ha hA hW₀ hW hΩ hcΩ hK hKΩ F hF hrank hFull (k:=upper q) (lower_pos q)
  refine ⟨δ,hδ,?_⟩
  intro ε hε hβ B Kp hKp hhigh t₀ w₀ U hUK θ
  obtain ⟨A,c,H,r,M,hA₁,hc,hH,hr,hM,hband⟩:=original_nonlinear_band C μ b s hC u v huv hh ha hA (fun i j=>(hs i j).1) hp hW₀.le hW B Kp hKp ε hβ hhigh hΩ hK hKΩ F hF hf
  let ψ:=baseBand (EuclideanSpace ℝ (Fin q))
  let J:=∫ y,‖ψ y‖
  let T:=∫ y,‖y‖*‖ψ y‖
  let p:=(pathLaw ρ) U
  let P:=condition (pathLaw ρ) U
  haveI : IsProbabilityMeasure (pathLaw ρ):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (ρ i))))
  have hp₀ : p≠0:=(cell_positive ρ sm hq hmin (fun i j=>(ENNReal.toReal_pos_iff.mp (block_weight_positive (μ i) (hp i) j)).1) t₀ w₀).ne'
  haveI : IsProbabilityMeasure P:=condition_probability _ _ hp₀
  have hθ : Measurable (fun w=>eucl (F (point Src w))):=continuous_eucl.measurable.comp (hf.comp (TrueCylinderGeometry.point_continuous Src).measurable)
  haveI : IsProbabilityMeasure θ:=Measure.isProbabilityMeasure_map (μ:=P) hθ.aemeasurable
  have hJ : 0≤J:=integral_nonneg (fun _=>norm_nonneg _)
  have hT : 0≤T:=integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hP : 0≤p.toReal⁻¹:=inv_nonneg.mpr ENNReal.toReal_nonneg
  apply cylinder_density θ (a:=δ-ε/2) (b:=c) (c:=c₁) (A:=H) (B:=J*A) (C:=J*(p.toReal⁻¹*L)) (D:=T+M)
    (by linarith only [hδ,hε]) hc hc₁ hH (mul_nonneg hJ hA₁.le) (mul_nonneg hJ (mul_nonneg hP hL.le)) (add_nonneg hT hM)
  filter_upwards [fine_enough t₀ (diameter Src) hr,hfour t₀ w₀] with R hR hExc
  obtain ⟨hR1,ht₀,hsmall⟩:=hR
  have hR₀:=zero_lt_one.trans_le hR1
  obtain ⟨hτ,hscale,hprice⟩:=cubic_scale hR₀
  let Bad:={p : Path (fun i=>Fintype.card (Fin h→Fin (m i)))×Path (fun i=>Fintype.card (Fin h→Fin (m i))) | (point Src p.1,p.2)∈bad b s u v hh ((h:ℝ)*W) K F (lower q*R) (upper q*R) (R^(-δ)) (advance sm hq hmin (2*Real.log R) (origin I) p.1)}
  have hraw : (P.prod (pathLaw ρ)) Bad≤p⁻¹*ENNReal.ofReal (L*R^(-c₁)):=hExc
  have hreal : (P.prod (pathLaw ρ)).real Bad≤p.toReal⁻¹*(L*R^(-c₁)):=by
    have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp₀) ENNReal.ofReal_ne_top) hraw
    rwa [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.rpow_nonneg hR₀.le _))] at h
  have hb:=hband t₀ w₀ hUK (t:=2*Real.log R) (N:=R^3) (mul_nonneg (by norm_num) (Real.log_nonneg hR1)) ht₀ (pow_pos hR₀ 3)
    (by rw [hscale];exact hR1) hsmall δ
  dsimp only [] at hb
  rw [hscale,hprice] at hb
  change bandNorm θ (scaledBand (R^3) ψ)≤H*R^(-δ+ε/2)+R⁻¹*T+J*(A*R^(-c))+J*(P.prod (pathLaw ρ)).real Bad+M*R⁻¹ at hb
  change bandNorm θ (scaledBand (R^3) ψ)≤_
  rw [show -(δ-ε/2) = -δ+ε/2 by ring]
  linarith only [hb,mul_le_mul_of_nonneg_left hreal hJ]
end MultiplicativeConvolutions.OriginalCylinderDensity
