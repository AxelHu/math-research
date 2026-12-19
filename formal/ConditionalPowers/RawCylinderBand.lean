import ConditionalPowers.BandFiniteMixture
import ConditionalPowers.ProductClockStop
import Mathlib.Tactic
/-! The band refinement identity is derived on actual measurable address fibres,
including zero-probability fine words. No independent refinement identities are
assumed for the observed measures. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.RawCylinderBand
open BandDeletion BandFiniteMixture

def restrictedObs {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μ : Measure X) (F : X → V) {I : Type*} (a : X → I) (i : I) : Measure V :=
  (μ.restrict (a ⁻¹' {i})).map F

theorem refine_law {X V I J : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [DecidableEq I]
    (μ : Measure X) (F : X → V) (hF : Measurable F)
    (a : X → I) (f : X → J) (hf : Measurable f) (p : J → I)
    (hp : ∀ x, p (f x) = a x) (i : I) :
    restrictedObs μ F a i =
      ∑ j ∈ Finset.univ.filter (fun j => p j = i), restrictedObs μ F f j := by
  classical
  let C := Finset.univ.filter fun j => p j = i
  have he : a ⁻¹' {i} = ⋃ j ∈ C, f ⁻¹' {j} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp x).trans hx⟩, rfl⟩
    · intro hx
      obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
      exact (hp x).symm.trans ((congrArg p hxj).trans (Finset.mem_filter.mp hj).2)
  have hs : μ.restrict (a ⁻¹' {i}) = ∑ j ∈ C, μ.restrict (f ⁻¹' {j}) := by
    rw [he,Measure.restrict_biUnion_finset (Set.pairwiseDisjoint_fiber f C)
      (fun j => hf (measurableSet_singleton j))]
    exact Measure.sum_coe_finset C (fun j => μ.restrict (f ⁻¹' {j}))
  unfold restrictedObs
  rw [hs]
  ext u hu
  simp only [Measure.finset_sum_apply, Measure.map_apply hF hu, C]

theorem coarse_le_fine {X V I J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype J] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → V) (hF : Measurable F) (a : X → I) (f : X → J) (hf : Measurable f)
    (p : J → I) (hp : ∀ x, p (f x) = a x) (K : V → ℂ) (hK : Measurable K)
    (B : ℝ) (hB : ∀ x, ‖K x‖ ≤ B) (P : Finset I) :
    (∑ i ∈ P, bandNorm K (restrictedObs μ F a i)) ≤
      ∑ j ∈ Finset.univ.filter (fun j => p j ∈ P), bandNorm K (restrictedObs μ F f j) := by
  classical
  let n := fun j => bandNorm K (restrictedObs μ F f j)
  calc
    _ ≤ ∑ i ∈ P, ∑ j ∈ Finset.univ.filter (fun j => p j=i), n j := by
      apply Finset.sum_le_sum
      intro i _
      rw [refine_law μ F hF a f hf p hp i]
      exact sum_band_norm K hK B hB _ (fun j => by
        dsimp only [restrictedObs]; infer_instance) _
    _ = _ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [n]

/-- A bounded measurable kernel tested on a genuine normalized conditional law
carries exactly the original word mass. Zero cylinders contribute zero too. -/
theorem weighted_band {X V I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → V) (a : X → I) (i : I) (K : V → ℂ) :
    bandNorm K (restrictedObs μ F a i) =
      μ (a ⁻¹' {i}) * bandNorm K ((ProbabilityTheory.cond μ (a ⁻¹' {i})).map F) := by
  let S := a ⁻¹' {i}
  by_cases hn : μ S = 0
  · have hz := Measure.restrict_eq_zero.mpr hn
    change bandNorm K ((μ.restrict S).map F) = μ S * _
    simp [hn,hz,bandNorm,LocalizedTail.smoothed]
  · have he : μ S • ProbabilityTheory.cond μ S = μ.restrict S := by
      unfold ProbabilityTheory.cond
      rw [← smul_assoc,smul_eq_mul,ENNReal.mul_inv_cancel hn (measure_ne_top μ _),one_smul]
    change bandNorm K ((μ.restrict S).map F) = μ S * _
    rw [← he,Measure.map_smul,band_norm_smul K _ (measure_lt_top μ S)]
end ConditionalPowers.RawCylinderBand
