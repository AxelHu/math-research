import ConformalFibres.Transfer
import ConformalFibres.BallMass

/-! A change of weights transferring lower-dimensional estimates to every
nonempty relatively open part of the original conditional support. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [StandardBorelSpace X] [Nonempty X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [HasBesicovitchCovering Y] {P : Measure Ω} [IsFiniteMeasure P] [P.IsOpenPosMeasure]
  {π : Ω → X} {F : X → Y} {R : Set X} {m : Measure Y}
  [IsLocallyFiniteMeasure m] [NoAtoms m]

/-- A lower ball exponent for one law transfers to the entire geometric
fibre for reference almost every point in the image. -/
theorem lower_fibre_reference (d : ChartBounds P π F univ m) {t : ℝ≥0}
    (h : ∀ᵐ y ∂(P.map π).map F, LocalPower (condDistrib id F (P.map π) y) t) :
    ∀ᵐ y ∂m, y ∈ range F → (t : ℝ≥0∞) ≤ dimH (F ⁻¹' {y}) := by
  have hac := d.image_equivalence.2
  rw [image_univ] at hac
  apply ae_imp_of_ae_restrict
  filter_upwards [(d.full_support_formula).filter_mono hac.ae_le, h.filter_mono hac.ae_le]
    with y hs hy
  rw [← hs]
  exact hy.le_support_dimH

/-- Each chart can have a different exceptional set and a different
antilipschitz embedding. The exceptional set in the conclusion works
simultaneously for all open sets. -/
theorem lower_open_support_of_cells (d : ChartBounds P π F R m)
    (t : ℕ → ℝ≥0)
    (hcell : ∀ i n, ∀ᵐ y ∂m, y ∈ (F ∘ π) '' d.cylinder i →
      (t n : ℝ≥0∞) ≤ dimH ((π '' d.cylinder i) ∩ F ⁻¹' {y})) :
    ∀ᵐ y ∂(P.map π).map F, ∀ U : Set X, IsOpen U →
      (U ∩ (condDistrib id F (P.map π) y).support).Nonempty →
      (⨆ n, (t n : ℝ≥0∞)) ≤ dimH (U ∩ (condDistrib id F (P.map π) y).support) := by
  have hall : ∀ᵐ y ∂m, ∀ i n, y ∈ (F ∘ π) '' d.cylinder i →
      (t n : ℝ≥0∞) ≤ dimH ((π '' d.cylinder i) ∩ F ⁻¹' {y}) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hcell i)
  filter_upwards [d.support_formula, hall.filter_mono d.toRegularCoding.output_ac.ae_le]
    with y hs hy
  intro U hU
  rw [hs]
  rintro ⟨x, hU₁, hx⟩
  obtain ⟨z, hz, hzR, hzF⟩ := (_root_.mem_closure_iff.mp hx) U hU hU₁
  obtain ⟨ω, rfl⟩ := d.onto z
  obtain ⟨i, hi, hsub⟩ := d.toRegularCoding.refineAt U hU ω hz hzR
  have himage : y ∈ (F ∘ π) '' d.cylinder i := ⟨ω, hi, hzF⟩
  refine iSup_le fun n => (hy i n himage).trans (dimH_mono ?_)
  exact fun z hz => ⟨hsub hz.1, subset_closure ⟨d.inside i hz.1, hz.2⟩⟩

/-- One lower bound on each embedded chart fibre suffices. No comparison
of two source laws on the symbolic space is needed. -/
theorem reweight_open_support (d : ChartBounds P π F R m)
    (T : ℕ → X → X) (hT : ∀ i, range (T i) = π '' d.cylinder i)
    (hanti : ∀ i, ∃ K, AntilipschitzWith K (T i))
    (t : ℕ → ℝ≥0)
    (hchart : ∀ i n, ∀ᵐ y ∂m, y ∈ range (F ∘ T i) →
      (t n : ℝ≥0∞) ≤ dimH ((F ∘ T i) ⁻¹' {y})) :
    ∀ᵐ y ∂(P.map π).map F, ∀ U : Set X, IsOpen U →
      (U ∩ (condDistrib id F (P.map π) y).support).Nonempty →
      (⨆ n, (t n : ℝ≥0∞)) ≤ dimH (U ∩ (condDistrib id F (P.map π) y).support) := by
  apply lower_open_support_of_cells d t
  intro i n
  obtain ⟨K, hK⟩ := hanti i
  filter_upwards [hchart i n] with y hy
  intro hy'
  have hm : y ∈ range (F ∘ T i) := by
    rw [range_comp, hT, image_image]
    exact hy'
  refine (hy hm).trans ((hK.le_dimH_image _).trans (dimH_mono ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(hT i) ▸ (show T i x ∈ range (T i) from ⟨x, rfl⟩), hx⟩

end ConformalFibres
