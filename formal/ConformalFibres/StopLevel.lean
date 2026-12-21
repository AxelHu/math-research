import ConformalFibres.WeakTail

/-! At a single contraction cut the source images can overlap. Bad output
events are charged using the original probabilities of the code cylinders. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

open ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]

/-- The radius R accounts for the diameter of a stopped image. No
multiplicity hypothesis on the enlarged sets E or on the images occurs. -/
structure StopLevel (P : Measure Ω) (π : Ω → X) (F : X → Y)
    (m : Measure Y) (p : ℝ) (r R B : ℝ≥0∞) where
  count : ℕ
  cell : Fin count → Set Ω
  cover : ∀ ω, ∃ i, ω ∈ cell i
  pos : ∀ i, P (cell i) ≠ 0
  total : ∑ i, P (cell i) ≤ 1
  image_measurable : ∀ i, MeasurableSet (π '' cell i)
  E : Fin count → Set X
  isOpen : ∀ i, IsOpen (E i)
  lower : ∀ i, ∀ x ∈ π '' cell i, closedEBall x r ⊆ E i
  upper : ∀ i, ∀ x ∈ π '' cell i, E i ⊆ closedEBall x R
  density : Fin count → Y → ℝ≥0∞
  measurable : ∀ i, Measurable (density i)
  normalized : ∀ i, (P.restrict (cell i)).map (F ∘ π) =
    P (cell i) • m.withDensity (density i)
  moment : ∀ i, (∫⁻ y, density i y ^ p ∂m) ^ (1 / p) ≤ B

namespace StopLevel

variable {P : Measure Ω} {π : Ω → X} {F : X → Y} {m : Measure Y}
  {p q : ℝ} {r R B : ℝ≥0∞} (d : StopLevel P π F m p r R B)

omit [StandardBorelSpace X] [Nonempty X] in
theorem region_pos (hπ : Measurable π) (i : Fin d.count) :
    P.map π (d.E i) ≠ 0 := by
  rw [Measure.map_apply hπ (d.isOpen i).measurableSet]
  intro hz
  apply d.pos i
  refine measure_mono_null (fun ω hω => ?_) hz
  exact d.lower i (π ω) (mem_image_of_mem π hω) (Metric.mem_closedEBall_self)

variable [IsFiniteMeasure P]

/-- Points without a good address. This set is Borel since each source
image is measurable. -/
def bad (h : Y → ℝ≥0∞) (M : ℝ≥0∞) : Set X :=
  (⋃ i, (π '' d.cell i) ∩ F ⁻¹' (highOutput (P.map π) F h (d.E i) M)ᶜ)ᶜ

theorem bad_measurable (hF : Measurable F) {h : Y → ℝ≥0∞} (hh : Measurable h)
    (M : ℝ≥0∞) : MeasurableSet (d.bad h M) := by
  exact (MeasurableSet.iUnion (fun i => (d.image_measurable i).inter
    (hF (measurable_highOutput (d.isOpen i) hh M).compl))).compl

theorem bad_mass (hπ : Measurable π) (hF : Measurable F)
    {h : Y → ℝ≥0∞} (hh : Measurable h) (hout : (P.map π).map F = m.withDensity h)
    {M : ℝ≥0∞} (hM : M ≠ 0) (hfin : M ≠ ∞) (hpq : p.HolderConjugate q) :
    P.map π (d.bad h M) ≤ B * (M⁻¹) ^ (1 / q) := by
  let A (i : Fin d.count) := highOutput (P.map π) F h (d.E i) M
  have hsub : π ⁻¹' d.bad h M ⊆ ⋃ i, (F ∘ π) ⁻¹' A i ∩ d.cell i := by
    intro ω hω
    obtain ⟨i, hi⟩ := d.cover ω
    refine mem_iUnion.mpr ⟨i, ?_, hi⟩
    by_contra hn
    exact hω (mem_iUnion.mpr ⟨i, mem_image_of_mem π hi, hn⟩)
  rw [Measure.map_apply hπ (d.bad_measurable hF hh M)]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  calc
    _ ≤ ∑ i, P (d.cell i) * (B * (M⁻¹) ^ (1 / q)) := by
      apply Finset.sum_le_sum
      intro i _
      have hA : MeasurableSet (A i) := measurable_highOutput (d.isOpen i) hh M
      rw [← Measure.restrict_apply ((hF.comp hπ) hA),
          ← Measure.map_apply (hF.comp hπ) hA, d.normalized,
          Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (highOutput_mass (d.isOpen i) (d.region_pos hπ i) hF
        hh hout hM hfin hpq (d.measurable i) (d.moment i)) _
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_left d.total _).trans (le_of_eq (one_mul _))

omit [BorelSpace X] in
theorem outside_bad {h : Y → ℝ≥0∞} {M : ℝ≥0∞} {x : X} (hx : x ∉ d.bad h M) :
    h (F x) * condDistrib id F (P.map π) (F x) (closedEBall x r) ≤
      M * P.map π (closedEBall x R) := by
  obtain ⟨i, hxi, hy⟩ := mem_iUnion.mp (not_not.mp hx)
  have hsmall : h (F x) * condDistrib id F (P.map π) (F x) (d.E i) <
      M * P.map π (d.E i) := not_le.mp hy
  exact (mul_le_mul_right (measure_mono (d.lower i x hxi)) _).trans
    (hsmall.le.trans (mul_le_mul_right (measure_mono (d.upper i x hxi)) _))

end StopLevel
end ConformalFibres
