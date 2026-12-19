import MultiplicativeConvolutions.ActualCalendarInformationComparison
import MultiplicativeConvolutions.FiniteExactEntropyAgreement

/-! At depth n log 2 the original real-depth grid and the nested
dyadic grid agree as observation sigma-algebras on every admissibly
bounded physical state; their different finite clipping capacities
do not change the observed information. -/
noncomputable section
namespace MultiplicativeConvolutions.RealGridAgreesDyadic

open Filter Topology MeasureTheory Set
open MultiplicativeConvolutions.DyadicObservationFiltration
open MultiplicativeConvolutions.DyadicFiniteInformation
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteExactEntropyAgreement
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open scoped Classical BigOperators

variable {X I : Type*}

theorem dyadicFloor_sigma_of_unclipped (U : X→I→ℝ) (L n : ℕ)
    (hB : ∀ x i,-(L:ℝ)≤(2:ℝ)^n*U x i ∧ (2:ℝ)^n*U x i≤(L:ℝ)) :
    MeasurableSpace.comap (fun x=>floorWord L (fun i=>(2:ℝ)^n*U x i)) inferInstance=gridSigma U n := by
  let F (x : X) := floorWord L (fun i=>(2:ℝ)^n*U x i)
  have hEq : (fun x i=>(F x i).val)=grid U n := by
    funext x i
    exact clipped_grid_matches L _ (hB x) i
  have hBack : (fun q : I→ℤ=>fun i=>clipCoordinate L (q i)) ∘ grid U n=F := rfl
  change MeasurableSpace.comap F inferInstance=gridSigma U n
  apply le_antisymm
  · have hm : Measurable (fun q : I→ℤ=>fun i=>clipCoordinate L (q i)) :=
      measurable_pi_lambda _ (fun i=>(measurable_of_countable (clipCoordinate L)).comp (measurable_pi_apply i))
    rw [←hBack]
    exact (hm.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have hm : Measurable (fun q : GridWord I L=>fun i=>(q i).val) :=
      measurable_pi_lambda _ (fun i=>(measurable_of_countable (fun p : GridCoordinate L=>p.val)).comp
        (measurable_pi_apply i))
    unfold gridSigma
    rw [←hEq]
    exact (hm.comp (Measurable.of_comap_le le_rfl)).comap_le

theorem exp_binary_depth (n : ℕ) : Real.exp ((n:ℝ)*Real.log 2)=(2:ℝ)^n := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

variable {J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

theorem realCalInfo_binary_depth (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) (n : ℕ)
    (c₀ : State I) (c : Flat V) (hc : boundedSlope c₀) :
    realCalInfo P C B μ g e hδ hE t ((n:ℝ)*Real.log 2) c₀ c=
      dyadicCalInfo P C B μ g e hδ hE t n c₀ c := by
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let F := obs P C c₀
  let r := (n:ℝ)*Real.log 2
  let L := radius B r
  let G (x : Letters m) := floorWord L (fun i=>Real.exp r*F x i)
  let k := calCut e hδ hE t (fun j=>(c₀ j).1) c
  let W := pre (X:=fun i=>Fin (m i)) k
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_floorWord _).comp <| measurable_pi_lambda _ fun i=>
    measurable_const.mul ((measurable_pi_apply i).comp hF)
  have hW : Measurable W := measurable_pre k
  have hFb (x : Letters m) (j : J) : |F x j|≤B := (readout_bound P C c₀ hc x j).trans (hB j)
  have hGsb : MeasurableSpace.comap G inferInstance=gridSigma F n := by
    have hEq : Real.exp r=(2:ℝ)^n := exp_binary_depth n
    change MeasurableSpace.comap (fun x=>floorWord L (fun i=>Real.exp r*F x i)) inferInstance=_
    rw [hEq]
    apply dyadicFloor_sigma_of_unclipped F
    intro x i
    apply abs_le.mp
    rw [←hEq,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (hFb x i) (Real.exp_pos r).le
    exact h.trans ((by nlinarith only [mul_nonneg (Real.exp_pos r).le (show 0≤(B:ℝ) by positivity)] :
      Real.exp r*(B:ℝ) ≤ 2*Real.exp r*(B:ℝ)).trans (radius_bound B r))
  have hDsb := finiteDyadic_sigma F B n (fun x i=>abs_le.mp (hFb x i))
  change finiteInformation κ W G=finiteInformation κ W (finiteDyadic F B n)
  rw [←labelInformation_finiteLabel_eq κ G hG W hW,
    ←labelInformation_finiteLabel_eq κ _ (measurable_finiteDyadic F hF B n) W hW,hGsb,hDsb]

theorem realCalInfo_binary_tendsto (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ)
    (c₀ : State I) (c : Flat V) (hc : boundedSlope c₀) :
    Tendsto (fun n : ℕ=>realCalInfo P C B μ g e hδ hE t ((n:ℝ)*Real.log 2) c₀ c) atTop
      (𝓝 (calExactInfo P C μ g e hδ hE t c₀ c)) := by
  simp_rw [realCalInfo_binary_depth P C B μ g e hδ hE hB t _ c₀ c hc]
  exact dyadicCalInfo_tendsto P C B μ g e hδ hE hB t c₀ c hc

end MultiplicativeConvolutions.RealGridAgreesDyadic
