import WeightedSpectrum.FourStop
import WeightedSpectrum.AffineEntropy
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Expanding a stationary measure at the actual first crossing.
Each cylinder has its original Bernoulli weight. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open MeasureTheory Finset Letter
open Affine.System (cell measurable_cell)

structure Stationary (S : System) (p : Law) (μ : Measure ℝ) : Prop where
  supported : μ.real (Set.Icc (0 : ℝ) 1)ᶜ = 0
  equation : ∀ U : Set ℝ, MeasurableSet U →
    μ.real U = ∑ e ∈ alphabet, p.prob e * μ.real (S.letter e ⁻¹' U)

variable {S : System} {p : Law} {μ : Measure ℝ}

theorem letter_continuous (S : System) (e : Letter) : Continuous (S.letter e) := by
  cases e with
  | high => exact (continuous_const.mul continuous_id).div_const _
  | low => exact continuous_id.div_const _
  | bit i => exact (continuous_id.add continuous_const).div_const _

theorem act_continuous (S : System) (w : Word) : Continuous (S.act w) := by
  induction w with
  | nil => exact continuous_id
  | cons e w ih => exact (S.letter_continuous e).comp ih

theorem Stationary.expand (h : S.Stationary p μ) (n : ℕ) (R : ℝ)
    {U : Set ℝ} (hU : MeasurableSet U) :
    μ.real U = ∑ w ∈ S.stops n R, weight p.prob w * μ.real (S.act w ⁻¹' U) := by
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

theorem Stationary.support (h : S.Stationary p μ) {R : ℝ} (hR : 0 ≤ R)
    {w : Word} {j : ℕ} {C : Costs S} (hj : j ∉ C.cells R (S.group w)) :
    μ.real (S.act w ⁻¹' cell R j) = 0 := by
  apply measureReal_mono_null _ h.supported
  intro x hx hmem
  have he : ⌊R*S.act w x⌋₊ = j := hx
  exact hj (he ▸ C.cells_mem hmem hR)

end WeightedSpectrum.Four.System
