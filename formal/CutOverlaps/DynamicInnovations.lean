import CutOverlaps.DynamicSmall
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Bounded martingale differences for arbitrary adapted tests.
The cumulative discrepancy available before the next draw is
orthogonal to its innovation. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {Ω : Type*} [M : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → MeasurableSpace Ω) (E : ℕ → Set Ω)
    (bounded : ∀ i, G i ≤ M) (incr : Monotone G)
    (known : ∀ i, MeasurableSet[G (i+1)] (E i))

def delta (i : ℕ) (x : Ω) :=
  posterior (G i) μ (E i) x - (E i).indicator (fun _ => (1:ℝ)) x

def deviation (m : ℕ) (x : Ω) := ∑ i ∈ range m, delta μ G E i x

include known

include incr in
omit [IsProbabilityMeasure μ] in
theorem visible (m : ℕ) : Measurable[G m] (deviation μ G E m) := by
  refine Finset.measurable_sum _ fun i hi => ?_
  have lt := mem_range.mp hi
  exact ((posterior_known _ _ _).mono (incr lt.le) le_rfl).sub
    (measurable_const.indicator (incr (Nat.succ_le_of_lt lt) _ (known i)))

include bounded

theorem bounded_delta (i : ℕ) : ∀ᵐ x ∂μ, ‖delta μ G E i x‖ ≤ 1 := by
  filter_upwards [within μ (bounded i) (bounded _ _ (known i))] with x hx
  unfold delta
  rw [Real.norm_eq_abs,abs_le]
  by_cases h : x ∈ E i
  · rw [Set.indicator_of_mem h]
    constructor <;> linarith only [hx.1,hx.2]
  rw [Set.indicator_of_notMem h,sub_zero]
  exact ⟨by linarith only [hx.1],hx.2⟩

theorem bounded_dev (m : ℕ) : ∀ᵐ x ∂μ, ‖deviation μ G E m x‖ ≤ m := by
  filter_upwards [ae_all_iff.mpr (bounded_delta μ G E bounded known)] with x hx
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hx i)).trans_eq ?_)
  simp

theorem delta_int (i : ℕ) : Integrable (delta μ G E i) μ :=
  Integrable.sub (integrable_condExp (m := G i))
    ((integrable_const (1:ℝ)).indicator (bounded _ _ (known i)))

theorem dev_int (m : ℕ) : Integrable (deviation μ G E m) μ :=
  integrable_finset_sum (range m) (fun i _ => delta_int μ G E bounded known i)

include incr in
theorem orthogonal (i : ℕ) :
    (∫ x, deviation μ G E i x * delta μ G E i x ∂μ) = 0 := by
  let f := deviation μ G E i
  let g := (E i).indicator (fun _ => (1:ℝ))
  have mf := visible μ G E incr known i
  have ig : Integrable g μ := (integrable_const _).indicator (bounded _ _ (known i))
  have bf := bounded_dev μ G E bounded known i
  have fi := (dev_int μ G E bounded known i).aestronglyMeasurable
  have fg : Integrable (f*g) μ := ig.bdd_mul fi bf
  have fp : Integrable (f*μ[g | G i]) μ := integrable_condExp.bdd_mul fi bf
  have e := condExp_mul_of_stronglyMeasurable_left mf.stronglyMeasurable fg ig
  change (∫ x, f x * (μ[g | G i] x - g x) ∂μ) = 0
  simp only [mul_sub]
  change (∫ x, (f*μ[g | G i]) x - (f*g) x ∂μ) = 0
  change μ[f*g | G i] =ᵐ[μ] f*μ[g | G i] at e
  rw [integral_sub fp fg,←integral_congr_ae e,integral_condExp (bounded i),sub_self]

end CutOverlaps.Dictionary.Past.Dynamic
