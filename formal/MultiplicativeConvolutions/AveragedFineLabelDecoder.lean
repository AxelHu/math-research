import MultiplicativeConvolutions.OriginalFineLabelDecoder
import MultiplicativeConvolutions.ConditionalDecoderAverage
import MultiplicativeConvolutions.RandomAffineReadout
import MultiplicativeConvolutions.IntegratedAffinePrefix

/-! Average the actual fine-label decoder over an independent coded state,
calendar and grid origin and over the actual incidence law conditioned
on its maximizing tube. Exceptional sets need not vary measurably. -/
noncomputable section
namespace MultiplicativeConvolutions.AveragedFineLabelDecoder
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

attribute [local irreducible] affineAt
set_option maxHeartbeats 1000000 in
include hPos hSlope hF in
theorem conditioned_affine_mean (S₀ : Measure (I→ℝ)) [IsProbabilityMeasure S₀]
    (lam : Measure (Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I))) [IsProbabilityMeasure lam] :
    let β := pairBeta m δ hδ
    ∀ A B : ℝ,A≤B →
    ∀ᶠ n : ℕ in atTop,∃ U : Submodule ℝ (EuclideanSpace ℝ I),
      let a (d : ℕ) := A-2*(d:ℝ)
      let s := Real.exp (-a (finrank ℝ U)*n)
      qualifies lam a β n U ∧
      affineMean (readMatrix Uᗮ.starProjection) C μ g e hδ hE Q F S₀ n 1≤
       (∫ z,affineMean (readMatrix z.2) C μ g e hδ hE Q F S₀ n (Real.exp (B*n))
         ∂condition lam (tube U s))+Real.log (5^(Fintype.card I):ℕ)+wordBudget m δ n*Real.exp (-(n:ℝ)) := by
  intro β A B hAB
  have hall := fine_label_decoder C lam δ hδ
  filter_upwards [hall A B hAB] with n hn
  obtain ⟨U,hU,hDec⟩ := hn
  let a (d : ℕ) := A-2*(d:ℝ)
  let s := Real.exp (-a (finrank ℝ U)*n)
  let T := tube (X:=Y) U s
  let η := condition lam T
  let P := S₀.prod Q
  have hp : 0<lam.real T := (Real.exp_pos _).trans_le hU
  haveI : IsProbabilityMeasure η := condition_probability lam T hp
  haveI : IsProbabilityMeasure P := by unfold P;infer_instance
  let Z := Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)
  let X₀ := (I→ℝ)×Ω
  let L (x : X₀) := affineAt (readMatrix Uᗮ.starProjection) C μ g e hδ hE n 1 (F x.2) x.1
  let G (z : X₀×Z) := affineAt (readMatrix z.2.2) C μ g e hδ hE n (Real.exp (B*n)) (F z.1.2) z.1.1
  let M := wordBudget m δ n
  let c := Real.log (5^(Fintype.card I):ℕ)
  have hF₀ : Measurable (fun x : X₀=>(F x.2,x.1)) := (hF.comp measurable_snd).prodMk measurable_fst
  have hmL : Measurable L := (measurable_affineAt _ C μ g e hδ hE _ _).comp hF₀
  have hmG : Measurable G := measurable_moving_affineAt C μ g e hδ hE _ _ _
    (continuous_readMatrix.measurable.comp (measurable_snd.comp measurable_snd)) _
    (hF.comp (measurable_snd.comp measurable_fst)) _ (measurable_fst.comp measurable_fst)
  have pos := (Measure.quasiMeasurePreserving_snd (μ:=S₀) (ν:=Q)).ae hPos
  have slope := (Measure.quasiMeasurePreserving_snd (μ:=S₀) (ν:=Q)).ae hSlope
  have hL₀ : Integrable L P := Integrable.of_bound hmL.aestronglyMeasurable M (pos.mono fun x hx=>by
    have h := affineAt_band (readMatrix Uᗮ.starProjection) C μ g e hδ hE n 1 (F x.2) x.1 hx
    exact (Real.norm_of_nonneg h.1).le.trans h.2)
  have hG₀ : Integrable G (P.prod η) := Integrable.of_bound hmG.aestronglyMeasurable M
    (((Measure.quasiMeasurePreserving_fst (μ:=P) (ν:=η)).ae pos).mono fun z hz=>by
      have h := affineAt_band (readMatrix z.2.2) C μ g e hδ hE n (Real.exp (B*n)) (F z.1.2) z.1.1 hz
      exact (Real.norm_of_nonneg h.1).le.trans h.2)
  have hM : 0≤M := Real.log_nonneg (by exact_mod_cast (show 1≤Fintype.card _ from Fintype.card_pos))
  have hc : 0≤c := Real.log_nonneg (by exact_mod_cast (Nat.one_le_pow (Fintype.card I) 5 (by decide)))
  refine ⟨U,hU,average_bad_fibers P η L G hL₀ hG₀ c M _ hc hM T (ae_condition_mem lam T (measurable_tube U s)) ?_⟩
  filter_upwards [pos,slope] with x hx hS
  have hl := affineAt_band (readMatrix Uᗮ.starProjection) C μ g e hδ hE n 1 (F x.2) x.1 hx
  refine ⟨hl.2,fun z=>(affineAt_band (readMatrix z.2) C μ g e hδ hE n _ (F x.2) x.1 hx).1,?_⟩
  obtain ⟨S,hSm,hSp,hSd⟩ := hDec (F x.2).1 hS
  refine ⟨S,hSm,(condition_real_le lam T S hSm).trans hSp,?_⟩
  intro z hz hnz
  let k := calCut e hδ hE n (fun i=>((F x.2).1 i).1) (F x.2).2
  unfold L G affineAt affineRaw
  exact hSd z hz hnz k (calCut_le_cap e hδ hE n (F x.2).1 (F x.2).2 hx)
    (stoppedPrefixWeight μ g k (F x.2).2) (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k (F x.2).2) x.1 x.1

end MultiplicativeConvolutions.AveragedFineLabelDecoder
