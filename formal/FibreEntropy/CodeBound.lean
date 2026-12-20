import FibreEntropy.Energy
import FibreEntropy.Profile

/-!
# The entropy charge for a deterministic carry record
-/

open Real MeasureTheory

namespace FibreEntropy
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P a : ℕ} {u : ℝ} {B : Sites}

def symbolCost (P a : ℕ) (u : ℝ) (q : ℕ × ℕ) (x : ℝ) : ℝ :=
  log (1+2*u) + log ((1+u)/u) * siteCost P a q x

theorem symbol_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P a : ℕ) (u : ℝ) (q : ℕ × ℕ) :
    Integrable (symbolCost P a u q) μ :=
  (integrable_const _).add ((integrable_cost μ P a q).const_mul _)

theorem code_slope (hu : 0 < u) : 0 ≤ log ((1+u)/u) :=
  Real.log_nonneg ((one_le_div hu).mpr (by linarith))

theorem symbol_integral (ha : 2 ≤ a) (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (hu : 0 < u) (q : ℕ × ℕ) :
    (∫ x, symbolCost P a u q x ∂μ) ≤ penalty u ((a : ℝ)^2 * energy μ) := by
  unfold symbolCost penalty
  rw [integral_add (integrable_const _) ((integrable_cost μ P a q).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_cost ha hP hQ _) (code_slope hu))

theorem carry_entropy {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {f : ℝ → α} {g : ℝ → β}
    (ha : 2 ≤ a) (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (hf : Observation f) (hg : Observation g)
    (h : ∀ x y, g x = g y → (∀ q ∈ B, carry P a x q = carry P a y q) → f x = f y) :
    entropy μ f - entropy μ g ≤ (B.card : ℝ) * (10 * profile ((a : ℝ)^2 * energy μ)) := by
  have hE : 0 ≤ (a : ℝ)^2 * energy μ := mul_nonneg (sq_nonneg _) (energy_nonneg _)
  apply optimize_penalty hE (Nat.cast_nonneg _)
  intro u hu
  let C := fun x : ℝ => ∑ q ∈ B, symbolCost P a u q x
  have hi : Integrable C μ :=
    integrable_finset_sum B fun q _ => symbol_integrable μ P a u q
  have hc : ∀ x, -log (reportWeight u (report P a B x)) ≤ C x := by
    intro x
    rw [report_length hu]
    exact Finset.sum_le_sum fun q _ => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cost_bound _ _ _ _) (code_slope hu))
  have hu' : ∀ x y, g x = g y → report P a B x = report P a B y → f x = f y :=
    fun x y he hz => h x y he (report_same hz)
  refine (decoding_entropy hf hg hu' (report_positive hu) (report_sum hu a B) hi hc).trans ?_
  unfold C
  rw [integral_finset_sum B (fun q _ => symbol_integrable μ P a u q)]
  refine (Finset.sum_le_sum (s := B) (fun q _ => symbol_integral ha hP hQ hu q)).trans ?_
  simp

end
end FibreEntropy
