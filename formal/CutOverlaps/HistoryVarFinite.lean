import CutOverlaps.HistoryVarConnected
import CutOverlaps.HistoryRouteUniform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy on a finite alphabet is continuous at the boundary
of the simplex. Aggregate probabilities before applying x log x. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary

omit [Nonempty A] in
theorem pool_price (μ : Measure A) [IsProbabilityMeasure μ]
    {Y : Type*} [Fintype Y] (r : A → Y) :
    Dictionary.price μ r = ∑ y, μ.real {i | r i = y} * bits (μ.real {i | r i = y}) := by
  rw [← Route.pool μ r (fun y => bits (μ.real {i | r i = y})),
    Dictionary.price,entropy,setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Cells.score,pointCost,pair_unit,blank_at,univ_inter,
    probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  rfl

variable {T : Type*} [TopologicalSpace T] (μ : T → Measure A)
    [prob : ∀ t, IsProbabilityMeasure (μ t)]

omit [Nonempty A] in
theorem continuous_mass (atoms : ∀ i, Continuous fun t => (μ t).real {i}) (S : Set A) :
    Continuous fun t => (μ t).real S := by
  have eq (t : T) : (μ t).real S = ∑ i, (μ t).real {i} * (S.indicator 1 i) := by
    rw [← integral_indicator_one (to_countable S).measurableSet,
      integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  simp_rw [eq]
  exact continuous_finset_sum _ fun i _ => (atoms i).mul continuous_const

omit [Nonempty A] in
theorem continuous_price {Y : Type*} (atoms : ∀ i, Continuous fun t => (μ t).real {i})
    (f : A → Y) : Continuous fun t => Dictionary.price (μ t) f := by
  let R := range f
  haveI : Fintype R := (finite_range f).fintype
  let r : A → R := rangeFactorization f
  have eq : label f = label r := by
    apply Cells.ext
    intro x
    ext y
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val (show r y = r x from e)⟩
  have formula (t : T) : Dictionary.price (μ t) f = Dictionary.price (μ t) r := by rw [Dictionary.price,Dictionary.price,eq]
  simp_rw [formula,pool_price]
  refine continuous_finset_sum _ (fun y _ => ?_)
  have c := continuous_mass μ atoms {i | r i = y}
  have e (x : ℝ) : x * bits x = -(x * Real.log x) / Real.log 2 := by
    rw [bits,mul_div_assoc',mul_neg]
  simp_rw [e]
  exact ((Real.continuous_mul_log.comp c).neg).div_const _

end CutOverlaps.History.Sets.Variation
