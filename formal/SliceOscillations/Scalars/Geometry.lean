import SliceOscillations.Scalars.Gap

/-! The graph laws are pairwise singular and the support of each is
an actual dilate of the maximal support, including the zero scale. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Geometry

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales Extreme Supports

theorem singular {a b : ℝ} (h : a ≠ b) : fibre a ⟂ₘ fibre b := by
  refine ⟨{p | ratio p = b},measurableSet_eq_fun measurable_ratio measurable_const,
    measure_eq_zero_iff_ae_notMem.mpr ?_,ae_iff.mp (Extreme.scale b)⟩
  filter_upwards [Extreme.scale a] with p hp g
  exact h (hp.symm.trans g)

theorem score (c : ℝ) : Score.score (fibre c) = c * Distribution.Angles.value id := by
  rw [← Score.upper_value,Score.score,← Supports.image,
    integral_map (Supports.continuous c).measurable.aemeasurable
    Score.value_meas.aestronglyMeasurable]
  exact integral_const_mul _ _

theorem subset {X : Set Space} (c : ℝ) (h : IsClosed X) :
    (fibre c).support ⊆ X ↔ MapsTo (dilate c) upper.support X := by
  rw [Supports.maps h]
  constructor
  · intro a
    have u : ∀ᵐ p ∂fibre c, p ∈ X :=
      (show ∀ᵐ p ∂fibre c, p ∈ (fibre c).support from support_mem_ae).mono fun _ m => a m
    exact ae_of_ae_map (measurable_draw _).aemeasurable u
  intro a
  exact support_subset_of_isClosed h
    ((ae_map_iff (measurable_draw c).aemeasurable h.measurableSet).mpr a)

theorem maximal_compact {x : Torus} {y : ℝ} (h : Main.Good x y) :
    IsCompact upper.support :=
  (Order.compact h.1).of_isClosed_subset isClosed_support
    (support_subset_of_isClosed (Tracks.closed _ _) (Support.on_graph h.2).2)

theorem exact_support {x : Torus} {y : ℝ} (h : Main.Good x y) (c : ℝ) :
    (fibre c).support = dilate c '' upper.support := by
  have l := ((maximal_compact h).image (Supports.continuous c)).isClosed
  exact Subset.antisymm ((subset c l).mpr fun _ m => mem_image_of_mem _ m)
    (image_subset_iff.mpr ((subset c isClosed_support).mp (Subset.refl _)))

theorem nested {x : Torus} {y : ℝ} (h : Main.Good x y) {c : ℝ} (a : c ∈ universal) :
    ∀ n : ℕ, (fibre (c^(n+1))).support ⊆ (fibre (c^n)).support := by
  intro n
  rw [exact_support h,exact_support h,pow_succ]
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,((criterion isClosed_support).mp a).2 hp,(product _ _ p).symm⟩

end SliceOscillations.Scalars.Geometry
