import MultiplicativeConvolutions.DisplacementForcesEntropy
import MultiplicativeConvolutions.LiftFiniteObservedCoupling
import MultiplicativeConvolutions.FairBitCoarsenedInformation

/-! Fine grid agreement lifts to an actual near displacement. Thus
exclusion of an original coupling supplies a uniform separating event
for the two fine label laws, regardless of grid translation. -/
noncomputable section
namespace MultiplicativeConvolutions.FineDisplacementDetection
open MeasureTheory Filter Set
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.DisplacementProgression
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.LiftFiniteObservedCoupling
open MultiplicativeConvolutions.FiniteMaximumAgreement
open scoped Classical BigOperators ENNReal

variable {J : Type*} [Fintype J]

def shiftedFineLabel (r : ℕ) (q : ℝ) (a ξ x : J→ℝ) : GridWord J r :=
  floorWord r (fun j=>q*(x j+a j)+ξ j)

omit [Fintype J] in
theorem measurable_shiftedFineLabel (r : ℕ) (q : ℝ) (a ξ : J→ℝ) :
    Measurable (shiftedFineLabel r q a ξ) :=
  (measurable_floorWord _).comp (measurable_pi_lambda _ fun j=>
    (measurable_const.mul ((measurable_pi_apply j).add measurable_const)).add measurable_const)

set_option maxHeartbeats 1200000 in
theorem fine_displacement_remainder
    (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ] (δ q : ℝ)
    (hq : 0<q) (hδ : q⁻¹≤δ) (r : ℕ)
    (a b ξ : J→ℝ)
    (ha : ∀ᵐ x ∂μ,∀ j,-(r:ℝ)≤q*(x j+a j)+ξ j ∧ q*(x j+a j)+ξ j≤r)
    (hb : ∀ᵐ x ∂μ,∀ j,-(r:ℝ)≤q*(x j+b j)+ξ j ∧ q*(x j+b j)+ξ j≤r)
    (hNo : ¬∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧
      π.map Prod.fst=μ ∧ π.map Prod.snd=μ ∧
      π.real (badDisplacement (a-b) δ)≤δ) :
    δ<remainderMass (obsWeight μ (shiftedFineLabel r q a ξ))
       (obsWeight μ (shiftedFineLabel r q b ξ)) := by
  let f := shiftedFineLabel r q a ξ
  let g := shiftedFineLabel r q b ξ
  have hf : Measurable f := measurable_shiftedFineLabel r q a ξ
  have hg : Measurable g := measurable_shiftedFineLabel r q b ξ
  obtain ⟨π,hF,hG,hM⟩ := lift_maximal_label_match μ μ f g hf hg
  have hPr : IsProbabilityMeasure π := by
    constructor
    have h := congrArg (fun α : Measure (J→ℝ)=>α univ) hF
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using h
  letI := hPr
  have hAa := (MeasurePreserving.mk measurable_fst hF).quasiMeasurePreserving.ae ha
  have hBa := (MeasurePreserving.mk measurable_snd hG).quasiMeasurePreserving.ae hb
  have hSub : badDisplacement (a-b) δ ≤ᵐ[π] {x | f x.1≠g x.2} := by
    filter_upwards [hAa,hBa] with x hA hB hNear he
    obtain ⟨j,hj⟩ := mem_iUnion.mp hNear
    have hFj := congrArg (fun w : GridWord J r=>(w j).val) he
    have h1 : ⌊q*(x.1 j+a j)+ξ j⌋=⌊q*(x.2 j+b j)+ξ j⌋ := by
      rw [←clipped_grid_matches r _ hA j,←clipped_grid_matches r _ hB j]
      exact hFj
    have hR := abs_lt_one_of_same_floor h1.symm
    change δ < |x.2 j-x.1 j-(a j-b j)| at hj
    rw [show q*(x.2 j+b j)+ξ j-(q*(x.1 j+a j)+ξ j)=
        q*(x.2 j-x.1 j-(a j-b j)) by ring,
      abs_mul,abs_of_pos hq] at hR
    have hLt : |x.2 j-x.1 j-(a j-b j)|<q⁻¹ := by
      rw [←one_div]
      exact (lt_div_iff₀ hq).mpr (by rwa [mul_comm])
    exact (not_lt_of_ge (hLt.le.trans hδ)) hj
  by_contra! h
  have hBad : π.real (badDisplacement (a-b) δ)≤δ := by
    change (π (badDisplacement (a-b) δ)).toReal≤δ
    have h₀ := (measure_mono_ae hSub).trans hM
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀
    rw [ENNReal.toReal_ofReal (remainderMass_nonneg _ _)] at h1
    exact h1.trans h
  exact hNo ⟨π,hPr,hF,hG,hBad⟩

end MultiplicativeConvolutions.FineDisplacementDetection
