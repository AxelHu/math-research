import CutOverlaps.LagRows

/-! The deterministic upper bound uses one clipped
collision sum per start. It is independent of how the
exceptional set is chosen. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags

variable {b : ℕ → ℤ → ℝ} {N L : ℝ} {C : ℕ → ℕ → ℝ}

def score (b : ℕ → ℤ → ℝ) (S : Finset ℕ) (T : Finset ℤ) :=
  ∑ t ∈ T, ∑ i ∈ S, b i t

def debt (S : Finset ℕ) (N L : ℝ) (C : ℕ → ℕ → ℝ) (i : ℕ) :=
  min N ((∑ j ∈ after S i, C i j)/L)

theorem score_bound (S : Finset ℕ) (T : Finset ℤ) (pos : 0 < L)
    (nn : ∀ i t, 0 ≤ b i t) (small : ∀ i, ∑ t ∈ T, b i t ≤ N)
    (price : ∀ i j, ∑ t ∈ T, b i t * b j t ≤ C i j) :
    score b S T ≤ (T.card:ℝ)*L + ∑ i ∈ S, debt S N L C i := by
  calc
    _ ≤ ∑ t ∈ T, (L + ∑ i ∈ S, charged S (fun i => b i t) L i) :=
      sum_le_sum fun t _ => column S (fun i => nn i t) pos
    _ = (T.card:ℝ)*L + ∑ i ∈ S, ∑ t ∈ T, charged S (fun i => b i t) L i := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
    _ ≤ _ := by
      refine add_le_add le_rfl (sum_le_sum ?_)
      intro i _
      have step (t) := charged_bound S (fun i => nn i t) pos i
      refine le_min ((sum_le_sum fun t _ => (step t).1).trans (small i)) ?_
      refine (sum_le_sum fun t _ => (step t).2).trans ?_
      rw [←sum_div,sum_comm]
      exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => price i j) pos.le

end CutOverlaps.Lags
