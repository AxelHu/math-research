import AnalyticOverlaps.FieldConstruct

/-!
# Generation of the constant field from a fast pair

The inputs refer only to the original system in the linearizing
coordinate and to a sequence of its distinct equal-length words.
There are no extra hypotheses about binary blocks, analytic inverse
branches, zero counts, or logarithmic derivatives.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω : Set ℂ} {R S a κ : ℝ} {i j : ι}

/-- A difference o(κ^length) on one disk suffices. For every index
the appended list is common to both words. For all sufficiently
large indices the estimates, branch identities and real steps in
Realized are valid. -/
theorem generate_constant
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) Ω)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖word φ (q n) z - word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    ∃ (r : ℝ) (ℓ : ℕ), 0 < r ∧ 64 * r ≤ S ∧ 0 < ℓ ∧
      Realized φ p q (discrepancies Ω φ p q) Ω (closedBall 0 r) ℓ R := by
  have h₀ := hroom (mem_closedBall_self hS.le)
  have hdif : φ i 0 ≠ φ j 0 := by rw [hlin _ h₀, mul_zero]; exact hj.symm
  obtain ⟨r, d, hr, hrs, hd, hsep⟩ :=
    separated_disk hφ h₀ (show 0 < S / 64 by positivity) hdif
  have h₂ : closedBall (0 : ℂ) (2 * r) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hroom
  obtain ⟨k, D, hb, hs⟩ := construct_blocks ho hΩ hφ hκ hl hlin ha ha' hr h₂ hd hsep
  refine ⟨r, k + 1, hr, by linarith, Nat.succ_pos _, ?_⟩
  apply original_translations ho hR hΩ hφ hκ hl hlin ha ha' hr
    ((closedBall_subset_closedBall (by linarith)).trans hroom)
    (isCompact_closedBall _ _) Subset.rfl (closedBall_subset_ball (by linarith))
    ball_subset_closedBall hb hs (twoWords_length k) he _ hδ
  · filter_upwards [hgap] with n hn z hz
    exact hn _ (closedBall_subset_closedBall (by linarith : 32 * r ≤ S) hz)
  · filter_upwards [hne] with n hn heq
    apply hn
    apply (branch_word hφ (p n)).analytic.eqOn_of_preconnected_of_eventuallyEq
      (branch_word hφ (q n)).analytic hc h₀
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz
    exact heq hz

end AnalyticOverlaps.Field
