import SpectralThresholds.Cycle

/-! The summable envelope forces periodic rational points with positive mass. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {b : ℕ}

/-- No monotonicity of the upper bound is needed in this direction. -/
theorem summable_atoms (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ)
    {s : ℕ → ℝ} (hs : Summable s)
    (he : ∀ m, 0 < m → bestSq μ (times b) first m ≤ s m) :
    ∀ᵐ x ∂μ, μ {x} ≠ 0 ∧ (∃ q : ℚ, ((q:ℝ) : Torus) = x) ∧
      ∃ n : ℕ, 0 < n ∧ (times b)^[n] x = x := by
  have hsum : Summable (bestSq μ (times b) first) := by
    apply (summable_nat_add_iff 1).mp
    exact ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
      (fun _ => best_nonneg _ _ _ _) (fun _ => he _ (Nat.succ_pos _))
  filter_upwards [no_null_rationals μ, periodic_of_summable
      (first_coordinate hb h) first_injective hsum] with x hx hn
  obtain ⟨n, hp, hc⟩ := hn
  obtain ⟨q,hq⟩ := rational_of_period hb hp hc
  exact ⟨hx q hq, ⟨q,hq⟩, ⟨n,hp,hc⟩⟩

end SpectralThresholds
