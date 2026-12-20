import SpectralThresholds.Witness

/-! Choice of all the Bernoulli parameters for the nonatomic example. -/

noncomputable section
namespace SpectralThresholds
open Filter
open scoped Topology

/-- Index zero can be discarded. The conclusion applies to any error profile
satisfying the dyadic sparse-label bound. -/
theorem bernoulli_parameters {s : ℕ → ℝ} (hs : DecreasingFromOne s)
    (hn : ∀ n, 0 ≤ s n) (h0 : Tendsto s atTop (𝓝 0)) (h : ¬ Summable s)
    {C : ℝ} (hC : 0 < C) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1/2) ∧ (¬ Summable p) ∧
      ∀ ε : ℕ → ℝ, DecreasingFromOne ε → (∀ m, 0 ≤ ε m) →
        (∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, C / (2:ℝ)^(i+(j+1)) * p (i+(j+1))) →
        (∀ m, 0 < m → ε m ≤ s m) ∧
        ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ε m ≤ δ * s m := by
  let v := fun k => min (1/2 : ℝ) ((2:ℝ)^k * drop s k / C)
  have hv (k) : 0 ≤ v k :=
    le_min (by norm_num) (div_nonneg
      (mul_nonneg (by positivity) (drop_nonneg hs k)) hC.le)
  have hcap (k) : C / (2:ℝ)^(k+1) * v (k+1) ≤ drop s (k+1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (drop s _)]
    apply (le_div_iff₀' hC).mp
    exact min_le_right _ _
  have hdiv : ¬ Summable (fun k => 1 * v k) := by
    simpa only [one_mul] using atomic_caps_diverge hs hn h0 h hC
  obtain ⟨p,hp,hp',_,he⟩ := normalized_witness (a := fun _ => 1)
    (C := fun k => C / (2:ℝ)^k) hs h0 (fun _ => zero_le_one)
    hv (fun _ => by positivity) hcap hdiv
  refine ⟨p, fun k => ⟨(hp k).1, (hp k).2.trans (min_le_left _ _)⟩, ?_, he⟩
  simpa only [one_mul] using hp'

end SpectralThresholds
