import CutOverlaps.LagControl

/-! Expected clipped collision at one deterministic start.
The test positions themselves will be averaged afterwards. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Profile

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    {n i : ℕ} (p : Process A) (b : Profile A n) (τ : A → ℝ) {L D ε : ℝ}

theorem integrable_debt (μ : Measure (Path A)) [IsFiniteMeasure μ] (S : Finset ℕ)
    (pos : 0 < L) (i : ℕ) : Integrable (fun x => debt S n L (b.pair τ x) i) μ := by
  apply Integrable.of_bound (b.measurable_debt τ S L i).aestronglyMeasurable n
  filter_upwards with x
  have h := b.debt_bounds τ S pos i x
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem one_start (S : Finset ℕ) (width : 0 < n) (pos : 0 < L)
    (cut : Controls (joint p.law (i+n : ℕ)) p.law D ε) (large : 0 ≤ D) (fee : 0 ≤ ε) :
    (∫ x, debt S n L (b.pair τ x) i ∂p.law) ≤
      D/L * (∑ j ∈ after S i, b.cost_mean p τ i j) + ε*n := by
  let P := joint p.law (i+n : ℕ)
  refine (clipped_transfer cut large fee (Nat.cast_pos.mpr width : 0 < (n:ℝ))
    (b.measurable_debt τ S L i) (fun x => (b.debt_bounds τ S pos i x).1)
    (fun x => (b.debt_bounds τ S pos i x).2)).trans ?_
  have ok (j) (_ : j ∈ after S i) := b.integrable_pair τ P i j
  have le := integral_mono (b.integrable_debt τ P S pos i)
    ((integrable_finset_sum _ ok).div_const L) (fun _ => min_le_right _ _)
  rw [integral_div,integral_finset_sum _ ok] at le
  refine add_le_add ((mul_le_mul_of_nonneg_left le large).trans_eq ?_) le_rfl
  unfold cost_mean
  rw [div_mul_eq_mul_div,mul_div_assoc]

end CutOverlaps.Lags.Profile
