import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single uncrossing move for an arbitrary probability law.
The meet and join need only be measurable. No discretization or ordered
topology on the lattice is needed to compare the integrals. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [Lattice X] [MeasurableSpace X]

def Submodular (f : X → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

def Test {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) : Prop :=
  ∀ (μ : Measure Y) [IsProbabilityMeasure μ], Integrable f μ

structure Operations (X : Type*) [Lattice X] [MeasurableSpace X] : Prop where
  meet : Measurable fun z : X × X => z.1 ⊓ z.2
  join : Measurable fun z : X × X => z.1 ⊔ z.2

/-- Twice the change in expectation contributed by a pair. -/
def change (f : X → ℝ) (z : X × X) : ℝ :=
  (f (z.1 ⊓ z.2) + f (z.1 ⊔ z.2)) - (f z.1 + f z.2)

namespace Operations

variable (op : Operations X) (μ : ProbabilityMeasure X)

/-- Take two independent observations from the same law and choose their
meet or their join with equal probabilities. -/
def uncross (op : Operations X) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  let ρ := (μ : Measure X).prod (μ : Measure X)
  let a := ρ.map (fun z => z.1 ⊓ z.2)
  let b := ρ.map (fun z => z.1 ⊔ z.2)
  ⟨(1 / 2 : ℝ≥0∞) • (a + b), by
    haveI : IsProbabilityMeasure a := Measure.isProbabilityMeasure_map op.meet.aemeasurable
    haveI : IsProbabilityMeasure b := Measure.isProbabilityMeasure_map op.join.aemeasurable
    constructor
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_add, mul_one, ENNReal.add_halves]⟩

theorem change_formula {f : X → ℝ} (hf : Test f) :
    Integrable (change f) ((μ : Measure X).prod (μ : Measure X)) ∧
    (∫ z, change f z ∂(μ : Measure X).prod (μ : Measure X)) =
      2 * ((∫ x, f x ∂(op.uncross μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  let m : X × X → X := fun z => z.1 ⊓ z.2
  let j : X × X → X := fun z => z.1 ⊔ z.2
  have hm : AEMeasurable m ρ := op.meet.aemeasurable
  have hj : AEMeasurable j ρ := op.join.aemeasurable
  haveI : IsProbabilityMeasure (ρ.map m) := Measure.isProbabilityMeasure_map hm
  haveI : IsProbabilityMeasure (ρ.map j) := Measure.isProbabilityMeasure_map hj
  have ha := hf (ρ.map m)
  have hb := hf (ρ.map j)
  have h₁ : Integrable (fun z => f (m z)) ρ :=
    (integrable_map_measure ha.aestronglyMeasurable hm).mp ha
  have h₂ : Integrable (fun z => f (j z)) ρ :=
    (integrable_map_measure hb.aestronglyMeasurable hj).mp hb
  have h₃ := (hf (μ : Measure X)).comp_fst (μ : Measure X)
  have h₄ := (hf (μ : Measure X)).comp_snd (μ : Measure X)
  refine ⟨(h₁.add h₂).sub (h₃.add h₄), ?_⟩
  change (∫ z, (f (m z) + f (j z)) - (f z.1 + f z.2) ∂ρ) =
    2 * ((∫ x, f x ∂(1 / 2 : ℝ≥0∞) • (ρ.map m + ρ.map j)) - ∫ x, f x ∂(μ : Measure X))
  have hleft : Integrable (fun z => f (m z) + f (j z)) ρ := h₁.add h₂
  have hright : Integrable (fun z => f z.1 + f z.2) ρ := h₃.add h₄
  rw [integral_sub hleft hright, integral_add h₁ h₂, integral_add h₃ h₄,
    integral_smul_measure, integral_add_measure ha hb,
    integral_map hm ha.aestronglyMeasurable, integral_map hj hb.aestronglyMeasurable]
  dsimp [ρ]
  rw [integral_fun_fst, integral_fun_snd]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem integral_le {f : X → ℝ} (hf : Test f) (hs : Submodular f) :
    (∫ x, f x ∂(op.uncross μ : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  have h : change f ≤ 0 := fun z => sub_nonpos.mpr (hs z.1 z.2)
  have h' := integral_nonpos (μ := (μ : Measure X).prod (μ : Measure X)) h
  rw [(op.change_formula μ hf).2] at h'
  linarith

end Operations

end AnalyticSpectrum.Uncross
