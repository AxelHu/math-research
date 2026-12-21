import TwoLines.SegmentZoom

/-!
# Unique tangent distribution of length on a straight segment
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology Tangent

variable {u v : ℂ}

theorem segmentLaw_scenery_continuous (hne : u ≠ v)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Continuous (boxScenery (segmentLaw u v) (along u v a)) :=
  inBox_continuous.comp (scenery_continuous
    (along_mem_support ha) (chord_boundary_null hne a))

theorem diameterLaw_box (hne : u ≠ v) : (diameterLaw u v : Measure ℂ) box = 1 := by
  have ha : (1/2:ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨t, ht⟩ := (scenery_chord_eventually hne ha).exists
  rw [← ht]
  exact scenery_full_box (along_mem_support ha) t

theorem diameterLaw_dim (hne : u ≠ v) :
    dimLower (inBox (diameterLaw u v) : Measure ↥box) = 1 := by
  rw [← dimLower_lift, inBox_lift (diameterLaw_box hne)]
  exact (segmentLaw_dimensions (chord_endpoints_ne hne)).1

theorem chord_tangent_iff (hne : u ≠ v) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (P : Distribution) :
    IsTangentDistribution (segmentLaw u v) (along u v a) P ↔
      P = atom (inBox (diameterLaw u v)) := by
  apply tangent_iff_of_tendsto (along_mem_support ha)
  exact tendsto_const_nhds.congr' ((scenery_chord_eventually hne ha).mono fun _ h =>
    congrArg inBox h.symm)

theorem segmentLaw_unique_tangent (hne : u ≠ v) :
    ∀ᵐ z ∂segmentLaw u v, ∀ P : Distribution,
      IsTangentDistribution (segmentLaw u v) z P ↔ P = atom (inBox (diameterLaw u v)) := by
  change ∀ᵐ z ∂lengthLaw.map (along u v), ∀ P : Distribution,
    IsTangentDistribution (segmentLaw u v) z P ↔ P = atom (inBox (diameterLaw u v))
  rw [(along_measurableEmbedding hne).ae_map_iff]
  exact lengthLaw_ae_interior.mono fun _ ha => chord_tangent_iff hne ha

theorem segmentLaw_tangentRegular (hne : u ≠ v) : TangentRegular (segmentLaw u v) := by
  filter_upwards [segmentLaw_unique_tangent hne] with z hz P hp
  rw [(hz P).mp hp]
  change ∀ᵐ (η : ProbabilityMeasure ↥box) ∂Measure.dirac (inBox (diameterLaw u v)),
    dimLower (η : Measure ↥box) = dimLower (segmentLaw u v)
  rw [ae_dirac_eq]
  exact (diameterLaw_dim hne).trans
    (segmentLaw_dimensions hne).1.symm

end
end TwoLines
