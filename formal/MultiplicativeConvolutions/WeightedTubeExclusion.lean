import MultiplicativeConvolutions.IncidenceTubeMeasure
/-! A sublevel certificate excludes every qualified tube in precisely that family; no global rank assumption on all planes is used. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedTubeExclusion
open MultiplicativeConvolutions.IncidenceTubeMeasure
open Set Module MeasureTheory Filter
open scoped Classical InnerProductSpace
open MultiplicativeConvolutions.TubeRankStability
open MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CompactDeficitIncidence
open MultiplicativeConvolutions.MaximalIncidenceTube
open MultiplicativeConvolutions.AnalyticTubeRates
variable {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]

theorem excludes_family [TopologicalSpace X] [T2Space X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν]
    (K Z : Set X) (hK : IsCompact K) (A : X→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (hA : ContinuousOn A K) (M₀ : ℕ→(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)→ℝ)
    (p₁ p₂ l N : ℕ) (q β a₀ : ℝ) (hβ : 0≤β)
    (lam : Measure (X×(EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I))) [IsProbabilityMeasure lam]
    (hcar : ∀ᵐ z ∂lam,z∈incidence K A M₀ p₁ p₂ l N q)
    (hmar : lam.map Prod.fst=(ν Z)⁻¹ • ν.restrict Z)
    (F : Submodule ℝ (EuclideanSpace ℝ I)→Prop)
    (α D : ℝ) (hα : 0<α) (hD : 0<D) (hgap : β*(Fintype.card I)<α*(a₀-2*(Fintype.card I)))
    (hsub : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),F U →∀ t,0<t→t<1→
      ν.real {x∈K | |opTest l ((A x).comp U.starProjection)|≤t}≤D*t^α) :
    ∀ᶠ n : ℕ in atTop,∀ U : Submodule ℝ (EuclideanSpace ℝ I),F U →
      ¬qualifies lam (fun d=>a₀-2*(d:ℝ)) β n U := by
  obtain ⟨R₀,hR₀⟩ := hK.bddAbove_image hA.norm
  let R := max R₀ 0
  have hR : 0≤R := le_max_right _ _
  obtain ⟨C,hC,hsmall⟩ := uniform_test_small (I:=I) (J:=J) l hR
  have hC₀ : 0≤D/ν.real Z := div_nonneg hD.le ENNReal.toReal_nonneg
  filter_upwards [eventual_uniform_exclusion (Fintype.card I) a₀ β α (D/ν.real Z) C hα hβ hC₀ hC hgap] with n hn
  intro U hF
  let t := Real.exp (-(a₀-2*(finrank ℝ U:ℝ))*n)
  have hu : finrank ℝ U≤Fintype.card I := U.finrank_le.trans_eq finrank_euclideanSpace
  obtain ⟨ht₀,ht₁,hlt⟩ := hn (finrank ℝ U) hu
  let S := {x∈K | |opTest l ((A x).comp U.starProjection)|≤C*t}
  have hm : MeasurableSet S := by
    have hcont := (AnalyticRestrictionTest.test_smooth (I:=I) (J:=J) l).continuous.comp
      CoordinateProjectionParameters.continuous_readMatrix
    exact (hK.isClosed.isClosed_le ((hcont.comp_continuousOn (hA.clm_comp continuousOn_const)).abs)
      continuousOn_const).measurableSet
  have hh : ∀ᵐ z ∂lam,z∈tube U t→z.1∈S := hcar.mono fun z hz hTube=>
    ⟨hz.1,hsmall (A z.1) ((hR₀ ⟨z.1,hz.1,rfl⟩).trans (le_max_left _ _))
      z.2 hz.2.1.1 hz.2.2.1 U t (Real.exp_pos _).le hTube⟩
  have hm₀ := transferred_mass ν lam Z hmar (tube U t) S hm hh
  apply not_le_of_gt
  apply hm₀.trans_lt
  calc
    ν.real S/ν.real Z ≤ (D*(C*t)^α)/ν.real Z := div_le_div_of_nonneg_right (hsub U hF (C*t) ht₀ ht₁) ENNReal.toReal_nonneg
    _ = (D/ν.real Z)*(C*t)^α := by ring
    _ < _ := hlt

end MultiplicativeConvolutions.WeightedTubeExclusion
