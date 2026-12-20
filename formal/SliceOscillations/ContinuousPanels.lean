import SliceOscillations.BLAsymptotic

/-! A continuous function on the compact fibre can be approximated by
a function constant on a single level of source cylinders. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.ContinuousPanels

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞} {n k : ℕ}

/-- Tests need only be continuous on the fibre. A measurable extension
is used to write their integrals on the ambient plane. -/
structure OnFibre (v : Circle) (y : ℝ) (φ : ℂ → ℝ) : Prop where
  measurable : Measurable φ
  continuous : ContinuousOn φ (slice v y)

theorem bound {φ : ℂ → ℝ} (h : OnFibre v y φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ slice v y, |φ z| ≤ L := by
  have c : IsCompact (slice v y) :=
    tiny.compact.inter_right (isClosed_singleton.preimage (continuous_project v))
  obtain ⟨L,hL⟩ := c.exists_bound_of_continuousOn h.continuous
  refine ⟨max L 0,le_max_right _ _,fun z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hL z hz).trans (le_max_left _ _)

theorem integrable_test (law : AtValue v y M) {φ : ℂ → ℝ} (h : OnFibre v y φ) :
    Integrable φ (κ v y) := by
  obtain ⟨L,_,b⟩ := bound h
  refine (integrable_const L).mono' h.measurable.aestronglyMeasurable ?_
  have full : ∀ᵐ z ∂κ v y, z ∈ slice v y := by
    rw [← law.supported]
    exact Measure.support_mem_ae
  filter_upwards [full] with z hz
  rw [Real.norm_eq_abs]
  exact b z hz

theorem approx {φ : ℂ → ℝ} (h : OnFibre v y φ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (k : ℕ) (b : Word k → ℝ),
      (∀ w, b w = 0 ∨ ∃ z ∈ slice v y, b w = φ z) ∧
      ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ δ := by
  have c : IsCompact (slice v y) :=
    tiny.compact.inter_right (isClosed_singleton.preimage (continuous_project v))
  obtain ⟨d,hd,u⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous h.continuous) δ pos
  obtain ⟨k,hk⟩ := ((tendsto_nhdsWithin_iff.mp shrinks).1.eventually (gt_mem_nhds hd)).exists
  refine ⟨k,sampled v y φ k ?_⟩
  intro w z hz t ht
  rw [← Real.dist_eq]
  exact (u z hz.1 t ht.1 ((distance hz.2 ht.2).trans_lt hk)).le

end SliceOscillations.ContinuousPanels
