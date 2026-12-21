import CutOverlaps.OddsShift

/-! The integrated scalar threshold theorem, including
measurability and integrability of the true entropy
function. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Odds
open Cells Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : Set Ω} {U V : Ω → ℝ}

def testCost (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) (t : ℝ) :=
  μ.real C * entropy μ C (test {x | U x ≤ t}) (label fun x => U x + V x)

theorem amount (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω)
    (U V : Ω → ℝ) (t : ℝ) : 0 ≤ testCost μ C U V t :=
  mul_nonneg measureReal_nonneg (entropy_nonneg μ (Set.toFinite C).measurableSet _ _)

theorem point (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω)
    (U V : Ω → ℝ) (t : ℝ) :
    testCost μ C U V t ≤ 4*∑ x, bill μ C U V x t := by
  refine (mul_le_mul_of_nonneg_left (bound μ C U V t) measureReal_nonneg).trans_eq ?_
  rw [sum_rule,mul_left_comm,mul_sum]
  exact congrArg (4 * ·) (sum_congr rfl fun x _ => by
    rw [moves,mul_add,mul_add]
    rfl)

omit [IsFiniteMeasure μ] in
theorem measurable_cost (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) :
    Measurable (testCost μ C U V) := by
  let state (t : ℝ) (x : Ω) := if U x ≤ t then true else false
  let data (q : Ω → Bool) :=
    μ.real C * entropy μ C (test {x | q x = true}) (label fun x => U x + V x)
  have ms : Measurable state := by
    refine measurable_pi_lambda _ fun x => ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have e : testCost μ C U V = data ∘ state := by
    funext t
    have same : {x | state t x = true} = {x | U x ≤ t} := by
      ext x
      by_cases h : U x ≤ t <;> simp [state,h]
    simp only [Function.comp_apply,data,same,testCost]
  rw [e]
  exact (measurable_of_countable data).comp ms

theorem integrated_threshold (live : 0 < μ.real C) (ind : apart μ C U V) :
    Integrable (testCost μ C U V) ∧
    (∫ t, testCost μ C U V t) ≤ 72*Real.sqrt (spread μ C U * spread μ C V) := by
  have hi : Integrable (fun t => 4*∑ x, bill μ C U V x t) :=
    (integrable_finset_sum _ (fun x _ => atom_i live ind x)).const_mul 4
  have below := point μ C U V
  have it := hi.mono' (measurable_cost μ C U V).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (amount μ C U V t)]
      exact below t))
  refine ⟨it,(integral_mono it hi below).trans ?_⟩
  rw [integral_const_mul]
  linarith only [total live ind]

end CutOverlaps.Dictionary.Odds
