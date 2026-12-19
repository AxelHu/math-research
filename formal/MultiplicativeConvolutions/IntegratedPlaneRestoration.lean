import MultiplicativeConvolutions.UniformPlaneRestoration
import MultiplicativeConvolutions.OriginalFineLabelDecoder
import MultiplicativeConvolutions.ConditionalDecoderAverage
import MultiplicativeConvolutions.RandomAffineReadout
import MultiplicativeConvolutions.IntegratedAffinePrefix

/-! Average the actual fine-label decoder over an independent coded state,
calendar and grid origin and over the actual incidence law conditioned
on its maximizing tube. Exceptional sets need not vary measurably. -/
noncomputable section
namespace MultiplicativeConvolutions.IntegratedPlaneRestoration
open MeasureTheory Filter Set Module
open scoped Classical BigOperators InnerProductSpace ENNReal
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.OriginalFineLabelDecoder
open MultiplicativeConvolutions.EuclideanFineCell
open MultiplicativeConvolutions.MaximalIncidenceTube
open MultiplicativeConvolutions.AffinePrefixReport
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.ConditionalDecoderAverage
open MultiplicativeConvolutions.RandomAffineReadout
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)
  (hSlope : ∀ᵐ x ∂Q,∀ i,|((F x).1 i).2|≤1)


open MultiplicativeConvolutions.UniformPlaneRestoration
open MultiplicativeConvolutions.PhysicalAffineWords
attribute [local irreducible] affineAt
set_option maxHeartbeats 750000 in
include hPos hSlope hF in
theorem restore_affine_mean (S₀ : Measure (I→ℝ)) [IsProbabilityMeasure S₀]
    (U : Submodule ℝ (EuclideanSpace ℝ I)) (n : ℝ) (hn : 0≤n) :
    affineMean (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)) C μ g e hδ hE Q F S₀ n 1≤
      affineMean (readMatrix Uᗮ.starProjection) C μ g e hδ hE Q F S₀ n 1+
        (finrank ℝ U:ℝ)*n+restoreCost C := by
  let P := S₀.prod Q
  haveI : IsProbabilityMeasure P := by unfold P;infer_instance
  let G (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (z : (I→ℝ)×Ω) := affineAt (readMatrix T) C μ g e hδ hE n 1 (F z.2) z.1
  have pos := (Measure.quasiMeasurePreserving_snd (μ:=S₀) (ν:=Q)).ae hPos
  have slope := (Measure.quasiMeasurePreserving_snd (μ:=S₀) (ν:=Q)).ae hSlope
  have hi (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) : Integrable (G T) P :=
    Integrable.of_bound ((measurable_affineAt _ C μ g e hδ hE n 1).comp ((hF.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
      (wordBudget m δ n) (pos.mono fun z hz=>by
        have h := affineAt_band (readMatrix T) C μ g e hδ hE n 1 (F z.2) z.1 hz
        exact (Real.norm_of_nonneg h.1).le.trans h.2)
  have hpath : ∀ᵐ z ∂P,G 1 z≤G Uᗮ.starProjection z+(finrank ℝ U:ℝ)*n+restoreCost C := by
    filter_upwards [slope] with z hz
    let k := calCut e hδ hE n (fun i=>((F z.2).1 i).1) (F z.2).2
    let p := stoppedPrefixWeight μ g k (F z.2).2
    have h := physical_restore C U n hn (F z.2).1 hz p (fun _=>ENNReal.toReal_nonneg)
      (stoppedPrefixWeight_sum μ g k (F z.2).2) z.1 z.1
    have he (w : Prefix k (fun i=>Fin (m i))) : grid 1 z.1 (X C (F z.2).1 n w)=
        ShiftedGridCoarseLists.shiftedIndex 1 z.1 (affineRead (readMatrix (1 : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)) C (F z.2).1 n w) :=
      grid_X C 1 _ _ _ _ w
    unfold G affineAt affineRaw
    simp_rw [he,grid_X] at h
    exact h
  have H := integral_mono_ae (hi 1) (((hi Uᗮ.starProjection).add (integrable_const _)).add (integrable_const _)) hpath
  rw [integral_add' ((hi Uᗮ.starProjection).add (integrable_const _)) (integrable_const _),
    integral_add' (hi Uᗮ.starProjection) (integrable_const _)] at H
  simpa only [integral_const,probReal_univ,one_smul] using H

end MultiplicativeConvolutions.IntegratedPlaneRestoration
