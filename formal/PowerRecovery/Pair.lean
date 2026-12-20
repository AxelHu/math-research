import PowerRecovery.Adaptive
import PowerRecovery.Conditions

/-! Two finite mixtures produce identical outputs for any adaptive
protocol, with a quantitative extra moment separating them. -/

noncomputable section
namespace PowerRecovery

open Grid

universe u

variable {n : ℕ} {D cap : ℝ} {β : Type u}

def WithinBudget (P : Protocol cap β n) (D : ℝ) : Prop :=
  ∀ f, IsMix f → ∑ i, (P.path f i).val ≤ n*(2*D)

theorem cap_budget (P : Protocol (2*D) β n) : WithinBudget P D := by
  intro f _
  calc
    _ ≤ ∑ _i : Fin n, (2*D) := Finset.sum_le_sum fun i _ => (P.path f i).property.2
    _ = (n : ℝ)*(2*D) := by simp

theorem budget_pair (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D)
    (P : Protocol cap β n) (hsum : WithinBudget P D) :
    ∃ f g, IsMix f ∧ IsMix g ∧ P.output f = P.output g ∧
      1/26 ≤ (1 + 256 * L n D) * (moment (256 * L n D) g - moment (256 * L n D) f) := by
  have he (j : Fin (n+1)) : 0 ≤ envelope j := envelope_nonneg j
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  have hl : 0 ≤ L n D := by linarith only [L_lower hn hD]
  exact indistinguishable (m := index n D) P (by positivity : 0 ≤ 2*D)
    hsum he (injective_nodes hn hD) (condition hn hD) (envelope_sum n)
    (by positivity) (ordinary_probe hn hD) (high_probe hn hD)

end PowerRecovery
