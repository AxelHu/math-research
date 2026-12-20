import SpectralThresholds.Thin

/-! Normalization by a running weighted sum preserves critical divergence. -/

noncomputable section
namespace SpectralThresholds
open Finset Real Filter
open scoped Topology

variable {q : ℕ → ℝ}

theorem thin_diverges (hq : ∀ i, 0 ≤ q i) (h : ¬ Summable q) :
    ¬ Summable (thin q) := by
  let g := fun i => log (reservoir q (i+1)) - log (reservoir q i)
  have hg (i) : 0 ≤ g i := (thin_nonneg hq i).trans (thin_log hq i)
  have huu : ¬ Summable g := by
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hg).mpr
    have eq (n) : ∑ i ∈ range n, g i = log (reservoir q n) := by
      unfold g
      rw [sum_range_sub (fun i => log (reservoir q i))]
      simp [reservoir]
    simp only [eq]
    exact tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop 1
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg hq).mp h))
  intro hs
  have ht : ∀ᶠ i in atTop, thin q i ≤ 1/2 :=
    (hs.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  apply huu
  apply (summable_nat_add_iff N).mp
  exact (((summable_nat_add_iff N).mpr hs).mul_left 2).of_nonneg_of_le
    (fun _ => hg _) (fun i => log_thin hq _ (hN _ (Nat.le_add_left N i)))

/-- Simultaneously meet all caps, keep the weighted series divergent, and
obtain a logarithmic bound on its partial sums. -/
theorem critical_cap {a v : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hv : ∀ k, 0 ≤ v k)
    (h : ¬ Summable (fun k => a k * v k)) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ v k) ∧
      (¬ Summable (fun k => a k * p k)) ∧
      ∀ n, ∑ i ∈ range n, a i * p i ≤ log (1 + ∑ i ∈ range n, a i * v i) := by
  let q := fun k => a k * v k
  have hq (k) : 0 ≤ q k := mul_nonneg (ha k) (hv k)
  let p := fun k => v k / reservoir q (k+1)
  have heq : (fun k => a k * p k) = thin q := by
    funext k
    exact (mul_div_assoc _ _ _).symm
  refine ⟨p, ?_, heq.symm ▸ thin_diverges hq h, ?_⟩
  · intro k
    exact ⟨div_nonneg (hv k) (reservoir_pos hq _).le,
      div_le_self (hv k) (reservoir_one hq _)⟩
  · intro n
    change ∑ i ∈ range n, (fun k => a k * p k) i ≤ _
    rw [heq]
    exact thin_prefix hq n

end SpectralThresholds
