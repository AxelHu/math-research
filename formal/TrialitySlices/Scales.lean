import TrialitySlices.LayerEnergy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Choosing the frequency exponents and closing the recurrence

The scale convention is `R = S ^ (1 + 1/p)` and the smoothing radius is
`S ^ (-(1 + τ))`. The strict dimension and regularity bounds leave room
to take `p > 3`, `τ > 0` and then a finite number of cancelled moments.
-/

namespace TrialitySlices

open Filter Finset
open scoped Topology

/-- Select the exponents in the order used in the proof of Proposition 5.1. -/
theorem choose_exponents {D α : ℝ} (hD6 : D ≤ 6)
    (hα : 0 < α) (hstrict : α < (2 * D - 11) / 4) :
    ∃ (p τ : ℝ) (m : ℕ), 3 < p ∧ 0 < τ ∧ 1 < (D - 1) / p ∧ (D - 1) / p < 2 ∧
      (1 - (D - 1) / p + (1 + τ) * (6 - D)) / 2 < -α * (1 + 1 / p) ∧
      1 - m * τ < -α * (1 + 1 / p) := by
  let f := fun s : ℝ ↦ (1 - (D - 1) / (3 + s) + (1 + s) * (6 - D)) / 2
  let g := fun s : ℝ ↦ -α * (1 + 1 / (3 + s))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have hzero : f 0 < g 0 := by
    unfold f g
    norm_num
    linarith
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < g s :=
    (hf.eventually_lt hg hzero).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1) : ∀ᶠ s : ℝ in 𝓝 0, s < 1).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hsg, hs1, hs⟩ := (hev.and (hsmall.and hpos)).exists
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - g s) / s)
  have hi := (div_lt_iff₀ hs).mp hm
  refine ⟨3 + s, s, m, by linarith, hs, ?_, ?_, hsg, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · unfold g at hi
    linarith

/-- The uniform envelope can control a whole family of observations.
In the application `B` is a proposed bound on all earlier dyadic
integrals. The estimate on increments is allowed to depend on it. -/
theorem bootstrap {I : Type*} {f : ℕ → I → ℝ} {r C M : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (start : ∀ i, f 0 i ≤ M)
    (step : ∀ (n : ℕ) (B : ℝ), 0 ≤ B → (∀ j ≤ n, ∀ i, f j i ≤ B) →
      ∀ i, f (n + 1) i ≤ f n i + C * r ^ n * (1 + B)) :
    ∀ n i, 1 + f n i ≤ (1 + M) * Real.exp (C * (1 / (1 - r))) := by
  let E := fun n : ℕ ↦ (1 + M) * Real.exp (C * ∑ j ∈ range n, r ^ j)
  have hE : ∀ n, 1 ≤ E n := by
    intro n
    have hs : 0 ≤ ∑ j ∈ range n, r ^ j := sum_nonneg (fun _ _ ↦ by positivity)
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hM)
      (Real.one_le_exp_iff.mpr (mul_nonneg hC hs))
  have hnext : ∀ n, E n * (1 + C * r ^ n) ≤ E (n + 1) := by
    intro n
    have he := Real.add_one_le_exp (C * r ^ n)
    rw [add_comm] at he
    apply (mul_le_mul_of_nonneg_left he (zero_le_one.trans (hE n))).trans
    unfold E
    rw [sum_range_succ, mul_add C, Real.exp_add, mul_assoc]
  have ih : ∀ n, ∀ j ≤ n, ∀ i, 1 + f j i ≤ E n := by
    intro n
    induction n with
    | zero =>
      intro j hj i
      have h := start i
      simpa [E, Nat.eq_zero_of_le_zero hj]
    | succ n ih =>
      intro j hj i
      apply le_trans _ (hnext n)
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · have hs := step n (E n - 1) (sub_nonneg.mpr (hE n))
          (fun k hk t ↦ by linarith [ih k hk t]) i
        linarith [ih n le_rfl i]
      · exact (ih j (Nat.le_of_lt_succ hj') i).trans
          (le_mul_of_one_le_right (zero_le_one.trans (hE n))
            (le_add_of_nonneg_right (by positivity)))
  intro n i
  exact (ih n n le_rfl i).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (geometric_cost hr hr1 n) hC))
    (by positivity))

end TrialitySlices
