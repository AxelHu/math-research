import CoordinateLaws.OptimalShape
import CoordinateLaws.Realization

/-! Exact loss for one fixed marginal, with a simultaneous maximizer for
the logarithmic objective, the normalized score and the exponential scale. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def logValue (q : ℝ) (d : ι → ℕ) := log (mass d) + (q - 1) * meanLog d

def value (q : ℝ) (d : ι → ℕ) := exp (logValue q d)

theorem value_le_iff {q : ℝ} (hq : 0 ≤ q) (c d e : ι → ℕ) :
    value q d ≤ value q e ↔ score q c d ≤ score q c e := by
  rw [value, value, exp_le_exp, score_eq, score_eq,
    div_le_div_iff_of_pos_right (by positivity : 0 < 1 + q), sub_le_sub_iff_right]
  rfl

theorem loss_formula [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    (q : ℝ) (d : ι → ℕ) :
    pressure q c - score q c d = log ((∑ i, (c i : ℝ) ^ q) / value q d) / (1 + q) := by
  have hm : (∑ i, (c i : ℝ) ^ q) = moment q c := by
    apply sum_congr rfl
    intro i _
    rw [rpow_def_of_pos (Nat.cast_pos.mpr (hc i)), mul_comm]
  rw [hm, value, log_div (moment_pos q c).ne' (exp_pos _).ne', log_exp,
    pressure, score_eq, ← sub_div, logValue]
  congr 1
  ring

theorem exact_loss [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ}
    (hc : ∀ i, 0 < c i) :
    ∃ k ∈ levels c, let d := candidate q c k
    Maximizes q c d ∧
    IsGreatest {v : ℝ | ∃ e, Feasible c e ∧ value q e = v} (value q d) ∧
    IsLeast {v : ℝ | ∃ e, Feasible c e ∧ pressure q c - score q c e = v}
      (log ((∑ i, (c i : ℝ) ^ q) / value q d) / (1 + q)) := by
  obtain ⟨k, hk, hd⟩ := finite_maximum hq hc
  refine ⟨k, hk, hd, ⟨⟨_, hd.1, rfl⟩, ?_⟩, ⟨⟨_, hd.1, loss_formula hc q _⟩, ?_⟩⟩
  · rintro _ ⟨e, he, rfl⟩
    exact (value_le_iff hq c _ _).mpr (hd.2 e he)
  · rintro _ ⟨e, he, rfl⟩
    rw [← loss_formula hc]
    exact sub_le_sub (le_refl _) (hd.2 e he)

end CoordinateLaws.Optimal
