import CutOverlaps.LagOne

/-! One estimate works for all word lengths, profiles,
clock functions and deterministic sets of starts. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (p : Process A)

theorem all_starts {η : ℝ} (fee : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ b : Profile A n, ∀ τ : A → ℝ,
      ∀ S : Finset ℕ, ∀ L : ℝ, 0 < L →
      (∫ x, ∑ i ∈ S, debt S n L (b.pair τ x) i ∂p.law) ≤
        D/L * (∑ i ∈ S, ∑ j ∈ after S i, b.cost_mean p τ i j) + (S.card:ℝ)*(η*n) := by
  obtain ⟨D,high,common⟩ := p.reverse_one id η fee
  refine ⟨D,high,?_⟩
  intro n width b τ S L pos
  have le (i : ℕ) := b.one_start p τ S width pos (i := i)
    (common (i+n : ℕ)) (zero_le_one.trans high) fee.le
  rw [integral_finset_sum _ (fun i _ => b.integrable_debt τ p.law S pos i)]
  refine (sum_le_sum fun i _ => le i).trans_eq ?_
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]

end CutOverlaps.Lags
