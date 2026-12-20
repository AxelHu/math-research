import WeightedSpectrum.AffineScale
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Expanding a stationary measure at the actual first crossing.
Each cylinder has its original Bernoulli weight. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open MeasureTheory Finset Letter

/-- The invariance equation of the affine IFS with uniform digits
inside each of its two classes. -/
structure Stationary (S : System) (α : ℝ) (μ : Measure ℝ) : Prop where
  supported : μ.real (Set.Icc (0 : ℝ) 2)ᶜ = 0
  equation : ∀ U : Set ℝ, MeasurableSet U →
    μ.real U = ∑ e ∈ S.alphabet, S.letterMass α (1-α) e * μ.real (S.letter e ⁻¹' U)

variable {S : System} {α : ℝ} {μ : Measure ℝ}

theorem letter_continuous (S : System) (e : Letter) : Continuous (S.letter e) := by
  cases e with
  | high j => exact ((continuous_const.mul continuous_id).add continuous_const).div_const _
  | low i => exact (continuous_id.add continuous_const).div_const _

theorem act_continuous (S : System) (w : Word) : Continuous (S.act w) := by
  induction w with
  | nil => exact continuous_id
  | cons e w ih => exact (S.letter_continuous e).comp ih

theorem Stationary.expand (h : S.Stationary α μ) (n : ℕ) (R : ℝ)
    {U : Set ℝ} (hU : MeasurableSet U) :
    μ.real U = ∑ w ∈ S.stops n R, S.weight α (1-α) w * μ.real (S.act w ⁻¹' U) := by
  induction n generalizing R U with
  | zero =>
    rw [stops, sum_singleton, weight_nil, one_mul]
    rfl
  | succ n ih =>
    by_cases hR : R ≤ 1
    · rw [stops, if_pos hR, sum_singleton, weight_nil, one_mul]
      rfl
    rw [h.equation U hU, S.stops_step (lt_of_not_ge hR)]
    refine sum_congr rfl fun e _ => ?_
    rw [ih (R * S.factor e) ((S.letter_continuous e).measurable hU), mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [weight_cons, mul_assoc]
    rfl

/-- Nat.floor agrees with the usual real-line cell index on the
support, since all points under consideration are nonnegative. -/
def cell (R : ℝ) (j : ℕ) : Set ℝ := {x | ⌊R*x⌋₊ = j}

theorem measurable_cell (R : ℝ) (j : ℕ) : MeasurableSet (cell R j) := by
  have h : Measurable (fun x : ℝ => ⌊R*x⌋₊) :=
    (measurable_const.mul measurable_id).nat_floor
  exact h (measurableSet_singleton j)

variable [IsProbabilityMeasure μ]

theorem cell_sum_le (S : System) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : ℝ) (w : Word) (C : Finset ℕ) :
    ∑ j ∈ C, μ.real (S.act w ⁻¹' cell R j) ≤ 1 := by
  let U := fun j : ↥C => S.act w ⁻¹' cell R j.val
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (Subtype.ext (Eq.trans (Eq.symm hx) hy))
  have hm : ∀ j, MeasurableSet (U j) :=
    fun j => (S.act_continuous w).measurable (measurable_cell _ j.val)
  rw [← sum_attach C (fun j => μ.real (S.act w ⁻¹' cell R j))]
  exact (measureReal_iUnion_fintype hd hm).symm.le.trans measureReal_le_one

theorem Stationary.support (h : S.Stationary α μ) {R : ℝ} (hR : 0 ≤ R)
    {w : Word} (hw : S.Valid w) {j : ℕ} (hj : j ∉ S.cells R (highs w) (lows w)) :
    μ.real (S.act w ⁻¹' cell R j) = 0 := by
  apply measureReal_mono_null _ h.supported
  intro x hx hmem
  have he : ⌊R*S.act w x⌋₊ = j := hx
  exact hj (he ▸ S.cells_mem hw hmem hR)

end WeightedSpectrum.Affine.System
