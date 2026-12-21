import TwoLines.MovingWindow

/-!
# Probabilities on the closed unit square

The continuous retraction is used solely to change the target type.
All the ambient scenery mass already lies in the square. In particular
the resulting probability has exactly the prescribed dilation formula.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

def clipCoord (x : ℝ) := max (-1) (min 1 x)

theorem clipCoord_bound (x : ℝ) : |clipCoord x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clipCoord_eq {x : ℝ} (h : |x| ≤ 1) : clipCoord x = x := by
  rw [clipCoord, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

def clipToBox (z : ℂ) : ↥box :=
  ⟨(clipCoord z.re : ℂ) + (clipCoord z.im : ℂ) * Complex.I, by
    simpa [box] using And.intro (clipCoord_bound z.re) (clipCoord_bound z.im)⟩

theorem clipToBox_continuous : Continuous clipToBox := by
  unfold clipToBox clipCoord
  fun_prop

theorem clipToBox_on {z : ℂ} (h : z ∈ box) : (clipToBox z).val = z := by
  simp only [clipToBox, clipCoord_eq h.1, clipCoord_eq h.2, Complex.re_add_im]

def inBox (η : ProbabilityMeasure ℂ) : ProbabilityMeasure ↥box :=
  η.map clipToBox_continuous.measurable.aemeasurable

theorem inBox_continuous : Continuous inBox :=
  ProbabilityMeasure.continuous_map clipToBox_continuous

def boxScenery (μ : Measure ℂ) [IsFiniteMeasure μ] (x : ℂ) (t : ℝ) :=
  inBox (scenery μ x t)

theorem inBox_lift {η : ProbabilityMeasure ℂ} (h : (η : Measure ℂ) box = 1) :
    (inBox η : Measure ↥box).map Subtype.val = (η : Measure ℂ) := by
  rw [inBox, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe clipToBox_continuous.measurable]
  have hall : ∀ᵐ z ∂(η : Measure ℂ), z ∈ box := (mem_ae_iff_prob_eq_one isClosed_box.measurableSet).mpr h
  exact (Measure.map_congr (hall.mono fun _ hz => clipToBox_on hz)).trans Measure.map_id

theorem dimLower_lift (ν : Measure ↥box) :
    dimLower (ν.map Subtype.val) = dimLower ν := by
  have he : MeasurableEmbedding (Subtype.val : ↥box → ℂ) :=
    MeasurableEmbedding.subtype_coe isClosed_box.measurableSet
  apply le_antisymm
  · apply le_dimLower
    intro S hm hp
    have hm' := he.measurableSet_image' hm
    have hp' : 0 < ν.map Subtype.val (Subtype.val '' S) := by
      rw [Measure.map_apply he.measurable hm', preimage_image_eq S Subtype.val_injective]
      exact hp
    exact (dimLower_le hm' hp').trans (isometry_subtype_coe.dimH_image S).le
  · apply le_dimLower
    intro S hm hp
    rw [Measure.map_apply he.measurable hm] at hp
    have hl := dimLower_le (hm.preimage he.measurable) hp
    exact hl.trans ((isometry_subtype_coe.dimH_image _).symm.le.trans
      (dimH_mono (image_preimage_subset _ _)))

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {x : ℂ}

theorem scenery_full_box (hx : x ∈ μ.support) (t : ℝ) :
    (scenery μ x t : Measure ℂ) box = 1 := by
  have hs : window x (dyadicRadius t) ⊆ blow x (dyadicRadius t) ⁻¹' box :=
    fun _ h => blow_mem_box (dyadicRadius_pos _) h
  rw [scenery_apply hx _ isClosed_box.measurableSet, inter_eq_right.mpr hs]
  exact ENNReal.inv_mul_cancel
    ((Measure.mem_support_iff_forall _).mp hx _ (window_mem_nhds x (dyadicRadius_pos _))).ne'
    (measure_ne_top _ _)

theorem scenery_lift (hx : x ∈ μ.support) (t : ℝ) :
    (boxScenery μ x t : Measure ↥box).map Subtype.val = (scenery μ x t : Measure ℂ) :=
  inBox_lift (scenery_full_box hx t)

theorem blow_preimage {r : ℝ} (hr : 0 < r) (x : ℂ) (S : Set ↥box) :
    blow x r ⁻¹' (Subtype.val '' S) ∩ window x r =
      (fun z : ↥box => x + (r:ℂ) * z.val) '' S := by
  ext y
  constructor
  · rintro ⟨⟨z, hz, he⟩, -⟩
    refine ⟨z, hz, ?_⟩
    change x + (r:ℂ) * z.val = y
    rw [he, blow, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), add_sub_cancel]
  · rintro ⟨z, hz, rfl⟩
    constructor
    · exact ⟨z, hz, by rw [blow, add_sub_cancel_left, mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr hr.ne')]⟩
    · rw [mem_window, add_sub_cancel_left]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hr]
      exact ⟨mul_le_of_le_one_right hr.le z.property.1, mul_le_of_le_one_right hr.le z.property.2⟩

theorem boxScenery_apply (hx : x ∈ μ.support) (t : ℝ) {S : Set ↥box}
    (hs : MeasurableSet S) :
    (boxScenery μ x t : Measure ↥box) S =
      μ ((fun z : ↥box => x + (dyadicRadius t:ℂ) * z.val) '' S) /
        μ (window x (dyadicRadius t)) := by
  have hm := (MeasurableEmbedding.subtype_coe isClosed_box.measurableSet).measurableSet_image' hs
  have he := congrArg (fun ρ : Measure ℂ => ρ (Subtype.val '' S)) (scenery_lift hx t)
  simp only [Measure.map_apply measurable_subtype_coe hm,
    preimage_image_eq S Subtype.val_injective] at he
  rw [he, scenery_apply hx _ hm, blow_preimage (dyadicRadius_pos t), ENNReal.div_eq_inv_mul]

end
end TwoLines
