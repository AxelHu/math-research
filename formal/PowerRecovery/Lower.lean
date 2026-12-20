import PowerRecovery.Pair
import PowerRecovery.Error

/-! End-to-end lower bounds for adaptive measurement of power moments.
They use actual polynomial probability mixtures and a real exponent p.
The error is expressed as its p-th power. -/

noncomputable section
namespace PowerRecovery

variable {n : ℕ} {p D cap : ℝ}

theorem budget_lower (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (hp : 1 ≤ p)
    (P : Protocol cap (ℝ → ℝ) n) (hsum : WithinBudget P D)
    (hfinite : ∀ f, IsMix f → FiniteError p f (P.output f)) :
    ∃ f, IsMix f ∧ 1 / ((52 : ℝ)^p * (1 + 32768 * n^2 * D)) ≤
        errorPower p f (P.output f) := by
  obtain ⟨f,g,hf,hg,he,ht⟩ := budget_pair hn hD P hsum
  have hz : 0 ≤ 256 * Grid.L n D := by linarith only [Grid.L_lower hn hD]
  have ha := hfinite g hg
  rw [← he] at ha
  rw [show 32768 * (n : ℝ)^2 * D = 256 * Grid.L n D by
    unfold Grid.L
    ring]
  rcases contrast_error hp hz hf hg (hfinite f hf) ha ht with h|h
  · rw [he] at h
    exact ⟨g,hg,h⟩
  · exact ⟨f,hf,h⟩

theorem adaptive_lower (hn : 1 ≤ n) (hD : (n : ℝ) ≤ D) (hp : 1 ≤ p)
    (P : Protocol (2*D) (ℝ → ℝ) n)
    (hfinite : ∀ f, IsMix f → FiniteError p f (P.output f)) :
    ∃ f, IsMix f ∧ 1 / ((52 : ℝ)^p * (1 + 32768 * n^2 * D)) ≤
        errorPower p f (P.output f) :=
  budget_lower hn hD hp P (cap_budget P) hfinite

end PowerRecovery
