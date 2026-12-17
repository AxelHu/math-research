import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Finite form of the tube extraction lemma. No closure property of the
family of tubes is used. Their number can greatly exceed the removal bound.
-/
namespace ConditionalPowers
open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- Greedy extraction inside one cell. We bound the number of selected
tubes against the original mass, not against a renormalized remainder. -/
theorem extract_tubes (p : ι → ℝ)
    (T : κ → Finset ι) (s : Finset ι) {δ : ℝ} (hd : 0 < δ) :
    ∃ (a : Finset ι) (Q : Finset κ), a ⊆ s ∧
      (∀ j, ∑ i ∈ a ∩ T j, p i ≤ δ) ∧
      (∀ i ∈ s, i ∉ a → ∃ j ∈ Q, i ∈ T j) ∧
      #Q * δ + ∑ i ∈ a, p i ≤ ∑ i ∈ s, p i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ j, ∑ i ∈ s ∩ T j, p i ≤ δ
    · exact ⟨s, ∅, Subset.rfl, h, by simp, by simp⟩
    push Not at h
    obtain ⟨j, hj⟩ := h
    have hn : (s ∩ T j).Nonempty := by
      by_contra! h0
      rw [h0, sum_empty] at hj
      exact (not_lt.mpr hd.le) hj
    obtain ⟨a,Q,ha,hq,hcov,hpay⟩ :=
      ih _ (sdiff_ssubset inter_subset_left hn)
    refine ⟨a, insert j Q, ha.trans sdiff_subset, hq, ?_, ?_⟩
    · intro i hi hia
      by_cases ht : i ∈ T j
      · exact ⟨j, mem_insert_self _ _, ht⟩
      obtain ⟨k, hk, hki⟩ := hcov i (mem_sdiff.mpr ⟨hi, fun h' => ht (mem_inter.mp h').2⟩) hia
      exact ⟨k, mem_insert_of_mem hk, hki⟩
    · have hcard : (#(insert j Q) : ℝ) ≤ #Q + (1 : ℝ) := by
        exact_mod_cast card_insert_le j Q
      have hs := sum_sdiff (f := p) (inter_subset_left (s₁ := s) (s₂ := T j))
      linarith [mul_le_mul_of_nonneg_right hcard hd.le]

/-- Sum of the costs of all intermediate levels of the square windows. -/
theorem window_exponent (b q α γ : ℝ) (L : ℕ) :
    b + (∑ i ∈ range L, (2 : ℝ)^i * (b-q+α)) - 2^L * (b-q+γ) =
      q - α - 2^L * (γ-α) := by
  induction L with
  | zero => simp; ring
  | succ L ih =>
    rw [sum_range_succ, pow_succ]
    linarith

/-- A finite list of windows suffices even for a small excess exponent. -/
theorem enough_windows (b q α γ : ℝ) (h : α < γ) :
    ∃ L : ℕ, b + (∑ i ∈ range L, (2 : ℝ)^i * (b-q+α)) - 2^L * (b-q+γ) < 0 := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt ((q-α)/(γ-α)) (by norm_num : (1:ℝ)<2)
  refine ⟨L, ?_⟩
  rw [window_exponent]
  exact sub_neg.mpr ((div_lt_iff₀ (by linarith : 0 < γ - α)).mp hL)

end ConditionalPowers
