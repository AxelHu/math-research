import MultiplicativeConvolutions.IntegratedAffinePrefix
import MultiplicativeConvolutions.FiniteShiftedReportContinuity

/-! For fixed duration and mesh the affine prefix entropy depends continuously on the full matrix. The report alphabet need not be bounded uniformly over matrices. -/
noncomputable section
namespace MultiplicativeConvolutions.AffineJnContinuity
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
open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.FiniteShiftedReportContinuity
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open Topology
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)



attribute [local irreducible] affineAt
set_option maxHeartbeats 1000000 in
include hF hPos in
theorem continuous_affineMean (ρ : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ρ j)] [∀ j,NoAtoms (ρ j)]
    (n a : ℝ) : Continuous (fun T : J→I→ℝ=>affineMean T C μ g e hδ hE Q F (Measure.pi ρ) n a) := by
  let S := Measure.pi ρ
  let A (T : J→I→ℝ) (z : (J→ℝ)×Ω) := affineAt T C μ g e hδ hE n a (F z.2) z.1
  let B (T : J→I→ℝ) (x : Ω) := ∫ u,A T (u,x) ∂S
  let M := wordBudget m δ n
  let f (z : (J→ℝ)×Ω) : (State I×Flat V)×(J→ℝ) := (F z.2,z.1)
  have hf : Measurable f := (hF.comp measurable_snd).prodMk measurable_fst
  have hA (T : J→I→ℝ) : Measurable (A T) := (measurable_affineAt T C μ g e hδ hE n a).comp hf
  have hp := (Measure.quasiMeasurePreserving_snd (μ:=S) (ν:=Q)).ae hPos
  have hb (T : J→I→ℝ) (x : Ω) (hx : ∀ i,0≤((F x).1 i).1) (u : J→ℝ) : ‖A T (u,x)‖≤M := by
    have h := affineAt_band T C μ g e hδ hE n a (F x) u hx
    rw [Real.norm_of_nonneg h.1];exact h.2
  have hi (T : J→I→ℝ) : Integrable (A T) (S.prod Q) :=
    Integrable.of_bound (hA T).aestronglyMeasurable M (hp.mono fun z hz=>hb T z.2 hz z.1)
  have hm (T : J→I→ℝ) : Measurable (B T) :=
    ((hA T).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have he (T : J→I→ℝ) : affineMean T C μ g e hδ hE Q F S n a=∫ x,B T x ∂Q := integral_prod_symm _ (hi T)
  have hB (T : J→I→ℝ) : ∀ᵐ x ∂Q,‖B T x‖≤M := hPos.mono fun x hx=>by
    have h : ∀ᵐ u ∂S,‖A T (u,x)‖≤M := Eventually.of_forall (hb T x hx)
    simpa only [B,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h
  rw [continuous_iff_seqContinuous]
  intro u U hu
  change Tendsto (fun l=>affineMean (u l) C μ g e hδ hE Q F S n a) atTop (𝓝 (affineMean U C μ g e hδ hE Q F S n a))
  simp only [he]
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · exact fun l=>(hm (u l)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun l=>hB (u l)
  · apply Eventually.of_forall
    intro x
    let z := F x
    let k := calCut e hδ hE n (fun i=>(z.1 i).1) z.2
    let p := stoppedPrefixWeight μ g k z.2
    let Y (T : J→I→ℝ) (w : Prefix k (fun i=>Fin (m i))) (j : J) := a*affineRead T C z.1 n w j
    have hY (w : Prefix k (fun i=>Fin (m i))) : Continuous (fun T=>Y T w) := by
      apply continuous_pi
      intro j
      apply continuous_const.mul
      apply continuous_const.mul
      apply continuous_finset_sum
      intro i _
      have hj : Continuous (fun T : J→I→ℝ=>T j) := continuous_apply j
      have hi : Continuous (fun y : I→ℝ=>y i) := continuous_apply i
      exact (hi.comp hj).mul continuous_const
    unfold B A affineAt affineRaw
    exact tendsto_finite_shift_entropy ρ p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k z.2)
      (fun l=>Y (u l)) (Y U) (fun w=>(hY w).continuousAt.tendsto.comp hu)

end MultiplicativeConvolutions.AffineJnContinuity
