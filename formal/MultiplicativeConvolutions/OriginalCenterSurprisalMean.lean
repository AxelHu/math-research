import MultiplicativeConvolutions.OriginalStoppedConditionalMean
import MultiplicativeConvolutions.CalendarCenterSurprisalBound
import MultiplicativeConvolutions.FiniteLabelSurprisal
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MultiplicativeConvolutions.CalendarCenterRealizedMass
import MultiplicativeConvolutions.PrefixPosteriorPositive
import MultiplicativeConvolutions.CalendarInformationBounds
import MultiplicativeConvolutions.CalendarCenterEntropyMeasurable
import MultiplicativeConvolutions.CalendarCenterFinitePrefix
import MultiplicativeConvolutions.CalendarBlockCenterEntropy
import MultiplicativeConvolutions.ActualFiniteInformationMeasurable
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Joint measurability and the mean lower bound for the finite
stopped-center entropy of the original revealed clock block. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCenterSurprisalMean

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open MultiplicativeConvolutions.CalendarCenterRealizedMass
open MultiplicativeConvolutions.PrefixPosteriorPositive
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarCenterSurprisalBound
open MultiplicativeConvolutions.FiniteLabelSurprisal
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open scoped Classical ENNReal BigOperators ProbabilityTheory

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)




omit [Fintype J] [∀ i,NeZero (m i)] in
theorem actual_calendar_letter_disintegration :
    (pathLaw μ).map (fun x : Path m=>(calendarPath g x,fun p : I×ℕ=>x p.1 p.2)) =
      (calLaw μ g) ⊗ₘ (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)) := by
  let u : Letters m→Path m := fun x i j=>x (i,j)
  let f : Path m→Flat V×Letters m := fun x=>(calendarPath g x,fun p=>x p.1 p.2)
  have hu : Measurable u := measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>measurable_pi_apply (i,j)
  have hf : Measurable f := (measurable_calendarPath g).prodMk
    (measurable_pi_lambda _ fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hQ : (Measure.infinitePi (fun p : I×ℕ=>μ p.1)).map u=pathLaw μ := original_path_unflatten μ
  change (pathLaw μ).map f=_
  rw [←hQ,Measure.map_map hf hu]
  exact actual_product_disintegration (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)

def flatLetters (x : Path m) : Letters m := fun p=>x p.1 p.2

omit [Fintype I] [Fintype J] [∀ i,NeZero (m i)] in
theorem measurable_flatLetters : Measurable (flatLetters : Path m→Letters m) :=
  measurable_pi_lambda _ fun p=>(measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

def blockWordLoss (q t : ℝ) : ℝ := -(Fintype.card I*cutCap δ t:ℕ)*Real.log q

theorem blockWordLoss_nonneg (q t : ℝ) (hq : 0<q) (hq₁ : q≤1) :
    0≤blockWordLoss (I:=I) (δ:=δ) q t :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.log_nonpos hq.le hq₁)

def truncatedCenterSurprisal (q t : ℝ) (z : State I) (cal : Flat V) (x : Letters m) : ℝ :=
  min (blockWordLoss (I:=I) (δ:=δ) q t) (centerSurprisal P C B μ g e hδ hE t z cal x)

theorem measurable_truncatedCenterSurprisal (q t : ℝ) :
    Measurable (fun y : (State I×Flat V)×Letters m=>truncatedCenterSurprisal P C B μ g e hδ hE q t y.1.1 y.1.2 y.2) :=
  measurable_const.min (measurable_centerSurprisal P C B μ g e hδ hE t)

omit [Fintype J] in
theorem truncatedCenterSurprisal_band (q t : ℝ) (hq : 0<q) (hq₁ : q≤1)
    (z : State I) (cal : Flat V) (x : Letters m) :
    0≤truncatedCenterSurprisal P C B μ g e hδ hE q t z cal x ∧
      truncatedCenterSurprisal P C B μ g e hδ hE q t z cal x≤blockWordLoss (I:=I) (δ:=δ) q t :=
  ⟨le_min (blockWordLoss_nonneg q t hq hq₁) (centerSurprisal_nonneg P C B μ g e hδ hE t z cal x),min_le_left _ _⟩

attribute [local irreducible] truncatedCenterSurprisal centerSurprisal centerCalEntropy

set_option maxHeartbeats 1200000 in
theorem original_center_surprisal_expectation (q t : ℝ) (hq : 0<q) (hq₁ : q≤1)
    (hAtom : ∀ i j,ENNReal.ofReal q≤μ i {j}) (z : State I) (hDelay : ∀ i,0≤(z i).1) :
    (∫ x,truncatedCenterSurprisal P C B μ g e hδ hE q t z (calendarPath g x) (flatLetters x) ∂pathLaw μ) =
      ∫ cal,centerCalEntropy P C B μ g e hδ hE t z cal ∂calLaw μ g := by
  let K := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let A := calLaw μ g
  let f (p : Flat V×Letters m) := truncatedCenterSurprisal P C B μ g e hδ hE q t z p.1 p.2
  let fAux (p : (State I×Flat V)×Letters m) := truncatedCenterSurprisal P C B μ g e hδ hE q t p.1.1 p.1.2 p.2
  let hMap (p : Flat V×Letters m) : (State I×Flat V)×Letters m := ((z,p.1),p.2)
  have hfAux : Measurable fAux := measurable_truncatedCenterSurprisal P C B μ g e hδ hE q t
  have hMapM : Measurable hMap := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hf : Measurable f := hfAux.comp hMapM
  have hInt : Integrable f (A ⊗ₘ K) := Integrable.of_bound hf.aestronglyMeasurable
    (blockWordLoss (I:=I) (δ:=δ) q t) (Eventually.of_forall fun p=>by
      have h := truncatedCenterSurprisal_band P C B μ g e hδ hE q t hq hq₁ z p.1 p.2
      change |truncatedCenterSurprisal P C B μ g e hδ hE q t z p.1 p.2|≤_
      exact (abs_of_nonneg h.1).trans_le h.2)
  let F (x : Path m) := (calendarPath g x,flatLetters x)
  have hF : Measurable F := (measurable_calendarPath g).prodMk measurable_flatLetters
  have hEq : (pathLaw μ).map F=A ⊗ₘ K := actual_calendar_letter_disintegration μ g
  change (∫ x,f (F x) ∂pathLaw μ)=_
  rw [←integral_map hF.aemeasurable hf.aestronglyMeasurable,hEq,Measure.integral_compProd hInt]
  apply integral_congr_ae
  have hSame : ∀ᵐ cal ∂A,∀ᵐ x ∂K cal,∀ p,g p.1 (x p)=cal p :=
    posterior_ae_same_calendar (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  filter_upwards [hSame] with cal hcal
  calc
    _ = ∫ x,centerSurprisal P C B μ g e hδ hE t z cal x ∂K cal := by
      apply integral_congr_ae
      filter_upwards [hcal] with x hx
      unfold f truncatedCenterSurprisal
      exact min_eq_right (centerSurprisal_le_word_budget P C B μ g e hδ hE t z cal x hDelay hx q hq hq₁ hAtom)
    _ = _ := by
      let k := calCut e hδ hE t (fun i=>(z i).1) cal
      let label := centerLabel P C B t z k
      have hL : Measurable (centerCalendarLabel P C B e hδ hE t z cal) :=
        (measurable_of_countable label).comp (measurable_pre k)
      unfold centerSurprisal centerCalEntropy
      exact integral_labelSurprisal (K cal) (centerCalendarLabel P C B e hδ hE t z cal) hL

end MultiplicativeConvolutions.OriginalCenterSurprisalMean
