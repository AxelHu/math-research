import SliceOscillations.Scalars.Extreme

/-! The support of the maximal law acts as a common reference set.
Admitting a scale is equivalent to containing a dilated copy of this support. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Supports

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales

def dilate (c : ℝ) (p : Space) : Space := (p.1,fun i => c * p.2 i)

def universal : Set ℝ := allowed upper.support

theorem continuous (c : ℝ) : Continuous (dilate c) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp continuous_snd))

theorem product (c d : ℝ) (p : Space) :
    dilate (c*d) p = dilate c (dilate d p) :=
  Prod.ext rfl (funext fun _ => mul_assoc _ _ _)

theorem image (c : ℝ) : upper.map (dilate c) = Extreme.fibre c := by
  rw [upper,Measure.map_map (continuous c).measurable measurable_graph]
  rfl

theorem maps {c : ℝ} {X : Set Space} (h : IsClosed X) :
    MapsTo (dilate c) upper.support X ↔ ∀ᵐ x ∂Stationary.base, draw c x ∈ X := by
  have pull : MapsTo (dilate c) upper.support X ↔ ∀ᵐ p ∂upper, dilate c p ∈ X := by
    refine ⟨fun m => ?_,fun a => ?_⟩
    · exact (show ∀ᵐ p ∂upper, p ∈ upper.support from support_mem_ae).mono fun _ hp => m hp
    exact support_subset_of_isClosed (h.preimage (continuous _)) a
  rw [pull]
  exact ae_map_iff measurable_graph.aemeasurable (h.preimage (continuous _)).measurableSet

theorem criterion {c : ℝ} {X : Set Space} (h : IsClosed X) :
    c ∈ allowed X ↔ c ∈ Icc (0:ℝ) 1 ∧ MapsTo (dilate c) upper.support X :=
  and_congr_right fun _ => (maps h).symm

theorem compact : IsCompact universal := Scales.compact isClosed_support

theorem one : 1 ∈ universal := by
  refine (criterion isClosed_support).mpr ⟨by simp,fun p hp => ?_⟩
  simpa only [dilate,one_mul,Prod.mk.eta] using hp

theorem zero {x : Torus} {y : ℝ} (h : Main.Good x y) : 0 ∈ universal := by
  have u := Support.all h.1 (Support.on_graph h.2)
  refine (criterion isClosed_support).mpr ⟨by simp,fun p _ => u ?_⟩
  exact ⟨p.1,Prod.ext rfl (funext fun _ => (zero_mul _).symm)⟩

theorem multiply {X : Set Space} (h : IsClosed X) {c d : ℝ}
    (m : c ∈ allowed X) (n : d ∈ universal) : c*d ∈ allowed X := by
  obtain ⟨c',p⟩ := (criterion h).mp m
  obtain ⟨d',q⟩ := (criterion isClosed_support).mp n
  refine (criterion h).mpr ⟨⟨mul_nonneg c'.1 d'.1,?_⟩,?_⟩
  · exact (mul_le_of_le_one_right c'.1 d'.2).trans c'.2
  intro a ha
  rw [product]
  exact p (q ha)

theorem contained {x : Torus} {y : ℝ} (h : Main.Good x y) :
    universal ⊆ allowed (Order.actual x y) := by
  intro d hd
  simpa only [one_mul] using multiply (Tracks.closed _ _) (endpoints h).2 hd

end SliceOscillations.Scalars.Supports
