import ChainDynamics.Limit
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Order.BooleanAlgebra.Defs

/-! A four-point Boolean lattice. The crossing event consists of two
disjoint rectangles. On the symmetric orbit each middle atom has mass
r, which changes to r - r². The example is an actual probability orbit. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Diamond

open MeasureTheory Filter Topology Finset
open scoped ENNReal

abbrev X := Bool × Bool

def a : X := (false, true)

def b : X := (true, false)

def D : Dimension X where
  dim := fun x => x.1.toNat + x.2.toNat
  strict := by
    intro x y
    rw [lt_iff_le_not_ge]
    rcases x with ⟨p, q⟩
    rcases y with ⟨u, v⟩
    cases p <;> cases q <;> cases u <;> cases v <;> decide
  modular := by
    intro x y
    rcases x with ⟨p, q⟩
    rcases y with ⟨u, v⟩
    cases p <;> cases q <;> cases u <;> cases v <;> decide

theorem hd : Measurable D.dim := measurable_of_countable _

theorem op : Operations X :=
  ⟨measurable_of_countable _, measurable_of_countable _⟩

theorem ab : a ≠ b := by decide

theorem incomparable : ¬(a ≤ b ∨ b ≤ a) := by decide

theorem cases_cross (z : X × X) : z ∈ crossings X ↔ z = (a, b) ∨ z = (b, a) := by
  change ¬(z.1 ≤ z.2 ∨ z.2 ≤ z.1) ↔ _
  rcases z with ⟨⟨p, q⟩, ⟨u, v⟩⟩
  cases p <;> cases q <;> cases u <;> cases v <;> decide

def mass (μ : ProbabilityMeasure X) (x : X) : ℝ := (μ : Measure X).real {x}

theorem rectangle (μ : ProbabilityMeasure X) (x y : X) :
    ((μ : Measure X).prod (μ : Measure X)).real ({x} ×ˢ {y}) = mass μ x * mass μ y := by
  unfold mass
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

theorem crossing_eq (μ : ProbabilityMeasure X) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) = 2 * mass μ a * mass μ b := by
  have hc : crossings X = ({a} ×ˢ {b}) ∪ ({b} ×ˢ {a}) := by
    ext ⟨x, y⟩
    rw [cases_cross]
    simp [or_comm]
  have hdis : Disjoint ({a} ×ˢ {b} : Set (X × X)) ({b} ×ˢ {a}) := by
    apply Set.disjoint_left.mpr
    rintro z hz hz'
    exact ab ((show z.1 = a from hz.1).symm.trans (show z.1 = b from hz'.1))
  rw [hc, measureReal_union hdis ((measurableSet_singleton b).prod (measurableSet_singleton a)),
    rectangle, rectangle]
  ring

theorem middle_change {x : X} (hx : x = a ∨ x = b) (z : X × X) :
    change (bit {x}) z = -bit (crossings X) z := by
  by_cases h : z ∈ crossings X
  · rw [show bit (crossings X) z = 1 from Set.indicator_of_mem h _]
    have hmeet : a ⊓ b = (false, false) := by decide
    have hjoin : a ⊔ b = (true, true) := by decide
    rcases (cases_cross z).mp h with rfl | rfl <;> rcases hx with rfl | rfl <;>
      simp only [change, inf_comm b a, sup_comm b a, hmeet, hjoin] <;>
      simp [bit, a, b]
  · rw [show bit (crossings X) z = 0 from Set.indicator_of_notMem h _]
    have h' : z.1 ≤ z.2 ∨ z.2 ≤ z.1 := not_not.mp h
    rcases h' with h' | h'
    · simp [change, inf_eq_left.mpr h', sup_eq_right.mpr h']
    · simp [change, inf_eq_right.mpr h', sup_eq_left.mpr h', add_comm]

theorem middle_step (μ : ProbabilityMeasure X) {x : X} (hx : x = a ∨ x = b) :
    mass (op.uncross μ) x = mass μ x - mass μ a * mass μ b := by
  have hs := measurableSet_singleton x
  have ht : Test (bit {x}) := fun _ _ => (integrable_const _).indicator hs
  have hh := (op.change_formula μ ht).2
  simp_rw [middle_change hx, integral_neg] at hh
  rw [bit_mass (D.measurable_crossings op hd), bit_mass hs, bit_mass hs, crossing_eq] at hh
  change -(2 * mass μ a * mass μ b) = 2 * (mass (op.uncross μ) x - mass μ x) at hh
  linarith

def start : ProbabilityMeasure X :=
  ⟨(1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b), by
    constructor
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_add, mul_one, ENNReal.add_halves]⟩

theorem start_mass {x : X} (hx : x = a ∨ x = b) : mass start x = 1 / 2 := by
  change ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b) : Measure X).real {x} = _
  rw [measureReal_def, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x), smul_eq_mul]
  rcases hx with rfl | rfl <;> simp [ab, ab.symm]

def law (n : ℕ) := op.iterate start n

def r (n : ℕ) := mass (law n) a

theorem symmetry (n : ℕ) : mass (law n) b = r n := by
  unfold r law
  induction n with
  | zero => exact (start_mass (Or.inr rfl)).trans (start_mass (Or.inl rfl)).symm
  | succ n ih =>
    rw [op.iterate_succ, middle_step _ (Or.inr rfl), middle_step _ (Or.inl rfl), ih]

theorem initial : r 0 = 1 / 2 := start_mass (Or.inl rfl)

theorem recurrence (n : ℕ) : r (n + 1) = r n - r n ^ 2 := by
  change mass (op.iterate start (n + 1)) a = _
  rw [op.iterate_succ, middle_step _ (Or.inl rfl)]
  change r n - r n * mass (law n) b = _
  rw [symmetry, sq]

theorem crossing (n : ℕ) : op.crossingProbability start n = 2 * r n ^ 2 := by
  change ((law n : Measure X).prod (law n : Measure X)).real (crossings X) = _
  rw [crossing_eq, symmetry]
  change 2 * r n * r n = _
  ring

end AnalyticSpectrum.Uncross.Diamond
