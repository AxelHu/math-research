import MultiplicativeConvolutions.PhysicalAffineWords
import MultiplicativeConvolutions.TubeBadPairs

/-! The original affine fine-label decoder, with one measurable exceptional
event for all actual cuts, all words and all values of the independent grid
shifts. The exceptional event may depend on the initial physical state,
not on the calendar or shifts. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalFineLabelDecoder
open Set Filter Module MeasureTheory
open scoped Classical InnerProductSpace BigOperators
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.PhysicalAffineWords
open MultiplicativeConvolutions.EuclideanFineCell
open MultiplicativeConvolutions.TubeBadPairs
open MultiplicativeConvolutions.MaximalIncidenceTube
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.CoordinateProjectionParameters
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i))
  {Y : Type*} [MeasurableSpace Y]

theorem fine_label_decoder (lam : Measure (Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)))
    [IsProbabilityMeasure lam] (δ : ℝ) (hδ : 0<δ) :
    let β := pairBeta m δ hδ
    ∀ A B : ℝ,A≤B →
    ∀ᶠ n : ℕ in atTop,∃ U : Submodule ℝ (EuclideanSpace ℝ I),
      let a (d : ℕ) := A-2*(d:ℝ)
      let s := Real.exp (-a (finrank ℝ U)*n)
      qualifies lam a β n U ∧ ∀ v : State I,(∀ i,|(v i).2|≤1) →
       ∃ S : Set (Y×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)),MeasurableSet S ∧
        lam.real S/lam.real (tube U s)≤Real.exp (-(n:ℝ)) ∧
        ∀ z∈tube U s, z∉S → ∀ k : I→ℕ,(∀ i,k i≤cutCap δ n) →
        ∀ (p : Prefix k (fun i=>Fin (m i))→ℝ), (∀ w,0≤p w) → ∑ w,p w=1 →
        ∀ u₀ u₁ : I→ℝ,
          H p (fun w=>shiftedIndex 1 u₀ (affineRead (readMatrix Uᗮ.starProjection) C v n w))≤
          H p (fun w=>shiftedIndex (Real.exp (B*n)) u₁ (affineRead (readMatrix z.2) C v n w))
           +Real.log (5^(Fintype.card I):ℕ) := by
  intro β A B hAB
  have hcard := pairBeta_budget m δ hδ
  have hM := radius_nonneg C
  have hall := simultaneous_bad_pairs lam A B β (2*wordRadius C) (coordConstant I)
    (by positivity) (norm_nonneg _) hAB
  filter_upwards [hall,eventually_ge_atTop 1] with n hn hn₁
  obtain ⟨U,hU,hall'⟩ := hn
  let a (d : ℕ) := A-2*(d:ℝ)
  let s := Real.exp (-a (finrank ℝ U)*n)
  refine ⟨U,hU,fun v hv=>?_⟩
  let W := BWord m (cutCap δ n)
  let R (w : W) := X C v n w.2
  let y (i : W×W) := R i.1-R i.2
  let t := coordConstant I*Real.exp (-B*n)
  let S := ⋃ i : W×W,bad (X:=Y) U (y i) s t
  have hr (i : W×W) : ‖y i‖≤(2*wordRadius C)*Real.exp (n:ℝ) :=
    (norm_sub_le _ _).trans ((add_le_add (norm_X C v hv n i.1.2) (norm_X C v hv n i.2.2)).trans_eq (by ring))
  refine ⟨S,MeasurableSet.iUnion (fun i=>measurable_bad U (y i) s t),hall' y hr (hcard n hn₁),?_⟩
  intro z hz hout k hk p hp hp₁ u₀ u₁
  let lift (w : Prefix k (fun i=>Fin (m i))) : W := ⟨fun i=>⟨k i,Nat.lt_succ_of_le (hk i)⟩,w⟩
  let F (w : Prefix k (fun i=>Fin (m i))) := grid (Real.exp (B*n)) u₁ (z.2 (X C v n w))
  have hdecode (w w' : Prefix k (fun i=>Fin (m i))) (h : F w=F w') :
      ‖Uᗮ.starProjection (X C v n w)-Uᗮ.starProjection (X C v n w')‖≤1 := by
    rw [←map_sub]
    apply le_of_lt
    by_contra! hsep
    apply hout
    apply mem_iUnion.mpr
    refine ⟨(lift w,lift w'),hz,hsep,?_⟩
    have H := fine_cell_bound (Real.exp (B*n)) (Real.exp_pos _) u₁ _ _ h
    change ‖z.2 (X C v n w-X C v n w')‖≤_
    rw [map_sub]
    simpa only [t,←Real.exp_neg,neg_mul] using H
  have hh := decoded_entropy F (fun w=>Uᗮ.starProjection (X C v n w)) u₀ p hp hp₁ hdecode
  simpa only [F,grid_X] using hh

end MultiplicativeConvolutions.OriginalFineLabelDecoder
