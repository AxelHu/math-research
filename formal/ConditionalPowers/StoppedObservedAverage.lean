import ConditionalPowers.StoppedAtomicMixture
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedObservedAverage
open StoppedCellWeights StoppedDoubleDeletion StoppedAtomicMixture BandFiniteMixture
  BandDeletion LocalizedTail DyadicEnergy
variable {I J X W V : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [MeasurableSpace X] [MeasurableSpace W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSingletonClass I] in
theorem measurable_band (w : I→ℝ) (τ : Measure X) [IsFiniteMeasure τ]
    (F : W×(I×X)→V) (hF : Measurable F) (K : V→ℂ) (hK : Measurable K) :
    Measurable (fun u=>bandNorm K (mixture w τ (fun i x=>F (u,i,x)))) := by
  let κ := atomic (fun i=>ENNReal.ofReal (w i)) (id:I→I)
  letI : IsFiniteMeasure κ := atomic_finite w
  have H := band_norm_moving_map (κ.prod τ) K hK F hF
  convert H using 1
  funext u
  rw [law w τ (fun z=>F (u,z)) (hF.comp (measurable_const.prodMk measurable_id))]

omit [MeasurableSingletonClass I] in
/-- After choosing a scale, the original prefix mixture incurs just the
weighted good-cell bound and the TWO discarded masses. The bound has no
factor proportional to the number of cells. -/
theorem average (σ : Measure W) (hσ : σ univ≤1) (label : I→J) (p h : I→ℝ)
    (hp : ∀ i,0≤p i) (hh : ∀ i,0≤h i) (hle : ∀ i,h i≤p i) (ht : ∑ i,p i≤1)
    (ξ τ : Measure X) [IsProbabilityMeasure ξ] [IsFiniteMeasure τ] (hτ : τ≤ξ)
    (F : W×(I×X)→V) (hF : Measurable F)
    (g : V→ℂ) (hg : Measurable g) (B : ℝ) (hB : ∀ x,‖g x‖≤B)
    (a : ℝ) (ha : 0<a) (A : ℝ≥0∞)
    (hA : ∀ j,(∫⁻ u,bandNorm (dilated g a) (mixture (kept label p h j) τ (fun i x=>F (u,i,x))) ∂σ)≤A) :
    (∫⁻ u,bandNorm (dilated g a) (mixture p ξ (fun i x=>F (u,i,x))) ∂σ) ≤
      A+(∫⁻ z,‖g z‖ₑ)*(ENNReal.ofReal (∑ i,(p i-h i))+(1-τ univ)) := by
  let G (u : W) (i : I) (x : X) := F (u,i,x)
  have hm (u : W) (i : I) : Measurable (G u i) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let k (j : J) := kept label p h j
  let q (j : J) := ENNReal.ofReal (initial label p j)
  let R (u : W) := remainder p h ξ τ (G u)
  have hTot : ∑ j,q j≤1 := by
    dsimp only [q]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>initial_nonneg label p hp j),total_initial]
    exact ENNReal.ofReal_le_one.mpr ht
  have hhTot := (Finset.sum_le_sum fun i (_:i∈Finset.univ)=>hle i).trans ht
  have hδ : (ξ-τ) univ=1-τ univ := by rw [Measure.sub_apply MeasurableSet.univ hτ,measure_univ]
  have hr (u : W) : R u univ=ENNReal.ofReal (∑ i,(p i-h i))+
      ENNReal.ofReal (∑ i,h i)*(1-τ univ) := by
    dsimp only [R]
    rw [remainder,Measure.add_apply,mass _ (fun i=>sub_nonneg.mpr (hle i)) _ _ (hm u),
      mass _ hh _ _ (hm u),measure_univ,mul_one,hδ]
  have hrm : Measurable (fun u=>R u univ) := by simpa only [hr] using
      (measurable_const : Measurable (fun _:W=>ENNReal.ofReal (∑ i,(p i-h i))+ENNReal.ofReal (∑ i,h i)*(1-τ univ)))
  have hrFin (u : W) : IsFiniteMeasure (R u) := ⟨(remainder_mass p h hh hle hhTot ξ τ hτ (G u) (hm u)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,(tsub_le_self : 1-τ univ≤1).trans_lt ENNReal.one_lt_top⟩)⟩
  have hf (j : J) (u : W) : IsFiniteMeasure (mixture (k j) τ (G u)) := ⟨by
    rw [mass _ (kept_nonneg label p h hp hh j) _ _ (hm u)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hbase : (∫⁻ u,R u univ ∂σ)≤ENNReal.ofReal (∑ i,(p i-h i))+(1-τ univ) := by
    apply (lintegral_mono (fun u=>remainder_mass p h hh hle hhTot ξ τ hτ (G u) (hm u))).trans
    rw [lintegral_const]
    exact mul_le_of_le_one_right' hσ
  change (∫⁻ u,bandNorm (dilated g a) (mixture p ξ (G u)) ∂σ)≤_
  have hsplit (u : W) := split label p h hp hh hle ξ τ hτ (G u) (hm u)
  simp_rw [hsplit]
  exact weighted_cells_with_deletion σ g hg B hB a ha (fun j u=>mixture (k j) τ (G u))
    hf q (fun _=>ENNReal.ofReal_lt_top) hTot R hrFin
    (fun j=>(measurable_band (k j) τ F hF _ (measurable_const.mul (hg.comp (measurable_const.smul measurable_id)))).aemeasurable)
    hrm.aemeasurable A _ hA hbase

#print axioms average
end ConditionalPowers.StoppedObservedAverage
