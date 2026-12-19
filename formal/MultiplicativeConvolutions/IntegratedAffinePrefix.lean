import MultiplicativeConvolutions.AffinePrefixReport
import MultiplicativeConvolutions.AveragedPrefixPrecision

/-! Integrated entropy of the literal affine intercept in arbitrary coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.IntegratedAffinePrefix
open Set MeasureTheory Filter
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.OriginalTaggedReportMean
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.RawPrefixReadout
open MultiplicativeConvolutions.DisclosureBudget
open MultiplicativeConvolutions.AveragedTaggedIncrement
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.AffinePrefixReport
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.ShiftedMeanBound
open MultiplicativeConvolutions.AveragedPrefixPrecision
open MultiplicativeConvolutions.IntegratedPrefixEndpoints
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)


def affineMean (S : Measure (J→ℝ)) (n a : ℝ) : ℝ :=
  ∫ z : (J→ℝ)×Ω,affineAt P C μ g e hδ hE n a (F z.2) z.1 ∂S.prod Q

attribute [local irreducible] affineAt rawAt
set_option maxHeartbeats 800000 in
include hF hPos in
theorem affineMean_close (S : Measure (J→ℝ)) [IsProbabilityMeasure S] (n a : ℝ) (ha : 0<a)
    (s b : ∀ i,Fin (m i)→ℝ) (σ : ∀ i,V i→ℝ)
    (hs : ∀ i j,s i j=σ i (g i j)) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hCal : ∀ᵐ x ∂Q,supportedCalendar μ g (F x).2) :
    |affineMean P C μ g e hδ hE Q F S n a-shiftMean P C μ g e hδ hE Q F S n a|≤
      Real.log (5^(Fintype.card J):ℕ) := by
  let M := S.prod Q
  let T (z : (J→ℝ)×Ω) : (State I×Flat V)×(J→ℝ) := (F z.2,z.1)
  have hm : Measurable T := (hF.comp measurable_snd).prodMk measurable_fst
  let A (z : (J→ℝ)×Ω) := affineAt P C μ g e hδ hE n a (F z.2) z.1
  let R (z : (J→ℝ)×Ω) := rawAt P C μ g e hδ hE n a (F z.2) z.1
  have hp := (Measure.quasiMeasurePreserving_snd (μ:=S) (ν:=Q)).ae hPos
  have hc := (Measure.quasiMeasurePreserving_snd (μ:=S) (ν:=Q)).ae hCal
  have hmA : Measurable A := (measurable_affineAt P C μ g e hδ hE n a).comp hm
  have hmR : Measurable R := (measurable_rawAt P C μ g e hδ hE n a).comp hm
  have hiA : Integrable A M := Integrable.of_bound hmA.aestronglyMeasurable (wordBudget m δ n) (hp.mono fun z hz=>by
    have H := affineAt_band P C μ g e hδ hE n a (F z.2) z.1 hz
    rw [Real.norm_of_nonneg H.1];exact H.2)
  have hiR : Integrable R M := Integrable.of_bound hmR.aestronglyMeasurable (wordBudget m δ n) (hp.mono fun z hz=>by
    have H := rawAt_band P C μ g e hδ hE n a (F z.2) z.1 hz
    rw [Real.norm_of_nonneg H.1];exact H.2)
  have he : (∫ z,R z ∂M)=shiftMean P C μ g e hδ hE Q F S n a := by rw [integral_prod _ hiR];rfl
  haveI : IsProbabilityMeasure M := by unfold M;infer_instance
  rw [←he]
  apply integral_abs_diff_le M A R hiA hiR
  filter_upwards [hc] with z hz
  unfold A R affineAt rawAt
  exact affine_center_grid_close P C μ g s b σ hs hMaps (F z.2).1 (F z.2).2 hz _ n a ha z.1

end MultiplicativeConvolutions.IntegratedAffinePrefix
