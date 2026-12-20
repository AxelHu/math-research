import DistinctPressure.StationaryFrame
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

/-! Integrating after prepending one independent letter. -/

namespace DistinctPressure

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Ω] {p : Measure ι}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem atom_weights_sum (q : Measure ι) [IsProbabilityMeasure q] :
    ∑ i, q.real {i} = 1 := by
  simp

theorem first_letter_integral {S : ι × Ω → Ω}
    (hs : MeasurePreserving S (p.prod μ) μ) {g : Ω → ℝ} (hg : Integrable g μ) :
    (∫ x, g x ∂μ) = ∑ i, p.real {i} * ∫ ω, g (S (i, ω)) ∂μ := by
  have hm : AEStronglyMeasurable g ((p.prod μ).map S) := by
    rw [hs.map_eq]
    exact hg.aestronglyMeasurable
  have hi := hs.integrable_comp_of_integrable hg
  calc
    (∫ x, g x ∂μ) = ∫ x, g x ∂(p.prod μ).map S := by rw [hs.map_eq]
    _ = ∫ x, (g ∘ S) x ∂p.prod μ := integral_map hs.measurable.aemeasurable hm
    _ = ∫ i, ∫ ω, (g ∘ S) (i, ω) ∂μ ∂p := integral_prod _ hi
    _ = _ := by
      rw [integral_fintype hi.integral_prod_left]
      simp

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite J]
  [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- A continuous finite frame indexed by a shift space gives a stationary
subspace law from a single measure-preserving prepend operation. -/
theorem stationaryFamily_of_prepend {S : ι × Ω → Ω}
    (hs : MeasurePreserving S (p.prod μ) μ) (T : ι → V →ₗ[ℝ] V)
    {F : Ω → J → V} (hc : Continuous F)
    (hstep : ∀ i ω, Submodule.span ℝ (range (F (S (i, ω)))) =
      (Submodule.span ℝ (range (F ω))).map (T i)) :
    StationaryFamily T (fun i => p.real {i}) μ
      (fun ω => Submodule.span ℝ (range (F ω))) := by
  letI := Fintype.ofFinite J
  refine ⟨fun ω => FiniteDimensional.span_of_finite _ (finite_range _),
    ⟨Fintype.card J, fun ω => finrank_frame_le _⟩,
    fun E hE => integrable_intersectionRank_frame hc μ E hE, ?_⟩
  intro E hE
  have hi := integrable_intersectionRank_frame hc μ E hE
  rw [first_letter_integral hs hi]
  simp_rw [hstep]

end DistinctPressure
