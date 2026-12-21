import CutOverlaps.LagCollisions
import Mathlib.MeasureTheory.Function.Floor

/-! Only finite words and integer clock readings are
observed. The profile is arbitrary, and the resulting
infinite-level costs are measurable bounded functions. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    {n : ℕ} (τ : A → ℝ)

theorem measurable_tick (i : ℕ) : Measurable (fun x => tick τ x i) := by
  apply Measurable.ceil
  exact Finset.measurable_fun_sum _ (fun k _ =>
    (measurable_of_countable τ).comp (measurable_pi_apply _))

namespace Profile

variable (b : Profile A n)

theorem measurable_pair (i j : ℕ) :
    Measurable (fun x => b.pair τ x i j) := by
  let f (z : (Word A n × Word A n) × ℤ × ℤ) := b.cost z.1.1 z.1.2 z.2.1 z.2.2
  exact (measurable_of_countable f).comp (((measurable_block i n).prodMk
    (measurable_block j n)).prodMk ((measurable_tick τ i).prodMk (measurable_tick τ j)))

theorem integrable_pair (μ : Measure (Path A)) [IsFiniteMeasure μ] (i j : ℕ) :
    Integrable (fun x => b.pair τ x i j) μ := by
  apply Integrable.of_bound (b.measurable_pair τ i j).aestronglyMeasurable n
  filter_upwards with x
  unfold pair
  have h := b.cost_bounds (block i n x) (block j n x) (tick τ x i) (tick τ x j)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem measurable_debt (S : Finset ℕ) (L : ℝ) (i : ℕ) :
    Measurable (fun x => debt S n L (b.pair τ x) i) := by
  exact measurable_const.min ((Finset.measurable_fun_sum _ fun j _ =>
    b.measurable_pair τ i j).div_const L)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] in
theorem debt_bounds (S : Finset ℕ) {L : ℝ} (pos : 0 < L) (i : ℕ) (x : Path A) :
    0 ≤ debt S n L (b.pair τ x) i ∧ debt S n L (b.pair τ x) i ≤ n :=
  ⟨le_min (Nat.cast_nonneg _) (div_nonneg (sum_nonneg fun _ _ =>
    (b.cost_bounds _ _ _ _).1) pos.le),min_le_left _ _⟩

end Profile
end CutOverlaps.Lags
