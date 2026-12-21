import TwoLines.SceneMeasurability

/-!
# Weak limits of empirical distributions

For a positive horizon T the image of length on [0,1) under
u ↦ scenery (T u) is exactly the average over [0,T). The outer
probabilities use the Borel structure of the weak topology.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

theorem lengthLaw_ae_interior : ∀ᵐ u ∂lengthLaw, u ∈ Ioo (0:ℝ) 1 := by
  apply (mem_ae_iff_prob_eq_one measurableSet_Ioo).mpr
  rw [lengthLaw, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ico_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

namespace Tangent

abbrev Distribution := ProbabilityMeasure (ProbabilityMeasure ↥box)

def atom (η : ProbabilityMeasure ↥box) : Distribution :=
  ⟨Measure.dirac η, inferInstance⟩

variable {path : ℝ → ProbabilityMeasure ↥box} {η : ProbabilityMeasure ↥box}

def empirical (hp : Measurable path) (T : ℝ) : Distribution :=
  ⟨lengthLaw.map (fun u => path (T * u)),
    Measure.isProbabilityMeasure_map
      (hp.comp (measurable_const.mul measurable_id)).aemeasurable⟩

theorem empirical_apply (hp : Measurable path) {T : ℝ} (hT : 0 < T)
    {S : Set (ProbabilityMeasure ↥box)} (hs : MeasurableSet S) :
    (empirical hp T : Measure (ProbabilityMeasure ↥box)) S =
      volume (path ⁻¹' S ∩ Ico 0 T) / ENNReal.ofReal T := by
  have hm : Measurable (fun u : ℝ => path (T * u)) :=
    hp.comp (measurable_const.mul measurable_id)
  change lengthLaw.map (fun u => path (T * u)) S = _
  rw [Measure.map_apply hm hs, lengthLaw, Measure.restrict_apply' measurableSet_Ico]
  have he : (fun u => path (T*u)) ⁻¹' S ∩ Ico (0:ℝ) 1 =
      (fun u => T*u) ⁻¹' (path ⁻¹' S ∩ Ico 0 T) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ico,
      mul_nonneg_iff_of_pos_left hT]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      (mul_lt_iff_lt_one_right hT).symm
  rw [he, Real.volume_preimage_mul_left hT.ne', abs_of_pos (inv_pos.mpr hT),
    ENNReal.ofReal_inv_of_pos hT, ENNReal.div_eq_inv_mul]

theorem integral_empirical (hp : Measurable path)
    (g : BoundedContinuousFunction (ProbabilityMeasure ↥box) ℝ) (T : ℝ) :
    (∫ y, g y ∂(empirical hp T : Measure (ProbabilityMeasure ↥box))) =
    ∫ u, g (path (T * u)) ∂lengthLaw :=
  integral_map (hp.comp (measurable_const.mul measurable_id)).aemeasurable
    g.continuous.measurable.aestronglyMeasurable

theorem empirical_tendsto (hp : Measurable path) (h : Tendsto path atTop (𝓝 η)) :
    Tendsto (empirical hp) atTop (𝓝 (atom η)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have he : (∫ y, g y ∂(atom η : Measure (ProbabilityMeasure ↥box))) =
      ∫ _ : ℝ, g η ∂lengthLaw := by
    change (∫ y, g y ∂Measure.dirac η) = _
    simp
  simp_rw [he, integral_empirical]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
  · exact Eventually.of_forall fun t =>
      (g.continuous.measurable.comp (hp.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards [lengthLaw_ae_interior] with u hu
    exact g.continuous.continuousAt.tendsto.comp
      (h.comp (tendsto_id.atTop_mul_const hu.1))

end Tangent

open Tangent

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ}

def IsTangentDistribution (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ)
    (P : Distribution) : Prop :=
  ∃ hx : x ∈ μ.support, MapClusterPt P atTop (empirical (boxScenery_measurable hx))

def TangentRegular (μ : Measure ℂ) [IsFiniteMeasure μ] : Prop :=
  ∀ᵐ x ∂μ, ∀ P : Distribution, IsTangentDistribution μ x P →
    ∀ᵐ (η : ProbabilityMeasure ↥box) ∂(P : Measure (ProbabilityMeasure ↥box)), dimLower (η : Measure ↥box) = dimLower μ

theorem tangent_iff_of_tendsto {η : ProbabilityMeasure ↥box}
    (hx : x ∈ μ.support) (h : Tendsto (boxScenery μ x) atTop (𝓝 η))
    (P : Distribution) : IsTangentDistribution μ x P ↔ P = atom η := by
  constructor
  · rintro ⟨hf, hc⟩
    exact eq_of_nhds_neBot (ClusterPt.mono hc (empirical_tendsto (boxScenery_measurable hf) h)).neBot
  · rintro rfl
    exact ⟨hx, (empirical_tendsto (boxScenery_measurable hx) h).mapClusterPt⟩

end
end TwoLines
