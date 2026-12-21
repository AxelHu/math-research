import LabelledTrees.Thresholds

/-!
# Cost of a deterministic finite stopping rule

For a survival sequence S the mass stopped at n is S n - S (n+1).
The proof below also works if only some of the stops are charged at
L n / x n. A separate bound can pay for timeouts.
-/

namespace LabelledTrees

open Finset

/-- Compare the cost of one trial to the drop of a square root. -/
theorem charge {δ L b s t : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hb : 0 < b)
    (ht : 0 ≤ t) (hst : t ≤ s) (hs : s ≤ b) :
    L / level δ L b * (s - t) ≤ 2 * δ * (Real.sqrt s - Real.sqrt t) := by
  have hsb := Real.sqrt_pos.mpr hb
  have hst' := Real.sqrt_le_sqrt hst
  have hs' := Real.sqrt_le_sqrt hs
  have he : L / level δ L b = δ / Real.sqrt b := by unfold level; field_simp
  rw [he, div_mul_eq_mul_div, div_le_iff₀ hsb]
  have hfac : s - t = (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) := by
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt (ht.trans hst)]
  rw [hfac]
  have hsum : Real.sqrt s + Real.sqrt t ≤ 2 * Real.sqrt b := by linarith
  have hp := mul_le_mul_of_nonneg_left hsum (mul_nonneg hδ.le (sub_nonneg.mpr hst'))
  linarith

/-- Conditions on a deterministic list of score thresholds used up to
and including index N. The last trial accepts every score at least one. -/
structure Rule (N : ℕ) (x : ℕ → ℝ) : Prop where
  earlier : ∀ i < N, 1 < x i
  last : x N ≤ 1
  positive : ∀ i ≤ N, 0 < x i

/-- Survival probabilities only need to contract before the last trial.
The last trial need not satisfy a power-law lower bound. -/
structure Survival (N : ℕ) (x : ℕ → ℝ) (κ c : ℝ) (S : ℕ → ℝ) : Prop where
  initial : S 0 ≤ 1
  nonneg : ∀ i ≤ N + 1, 0 ≤ S i
  decreases : ∀ i ≤ N, S (i + 1) ≤ S i
  hazard : ∀ i < N, S (i + 1) ≤ S i * (1 - c * x i ^ (-κ))

/-- One finite rule works for all experiments satisfying the same hazard
bound, without a specified speed of divergence or independence. -/
theorem finite_plan {κ c δ : ℝ} {L : ℕ → ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) (hL : ∀ n, 0 < L n)
    (hdiv : ¬Summable (fun n ↦ L n ^ (-κ))) :
    ∃ (N : ℕ) (x : ℕ → ℝ), Rule N x ∧
      ∀ S, Survival N x κ c S →
        (∑ i ∈ range (N + 1), L i / x i * (S i - S (i + 1))) ≤ 2 * δ := by
  let b := budget κ c δ L
  let x := threshold κ c δ L
  obtain ⟨N, hlast, hearly⟩ := terminal hκ hc hc' hδ hL hdiv
  have hb : ∀ i ≤ N, 0 < b i := fun i hi ↦
    budget_pos hκ hc hc' (fun j hj ↦ hearly j (hj.trans_le hi))
  have hx : ∀ i ≤ N, 0 < x i := by
    intro i hi
    exact div_pos (mul_pos (hL i) (Real.sqrt_pos.mpr (hb i hi))) hδ
  refine ⟨N, x, ⟨hearly, hlast, hx⟩, ?_⟩
  intro S W
  have bound : ∀ i ≤ N, S i ≤ b i := by
    intro i hi
    induction i with
    | zero =>
      simpa only [b, budget] using W.initial
    | succ i ih =>
      have hi' : i < N := hi
      have hs := (prob_small hκ hc hc' (hearly i hi')).2
      apply (W.hazard i hi').trans
      unfold b
      rw [budget_step κ c δ L i (hearly i hi')]
      exact mul_le_mul_of_nonneg_right (ih hi'.le) (sub_nonneg.mpr hs.le)
  let f (i : ℕ) := Real.sqrt (S i)
  calc
    _ ≤ ∑ i ∈ range (N + 1), 2 * δ * (f i - f (i + 1)) := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      exact charge hδ (hL i) (hb i hi') (W.nonneg _ (Nat.succ_le_succ hi'))
         (W.decreases i hi') (bound i hi')
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      apply mul_le_of_le_one_right (by positivity)
      have hf : f 0 ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt W.initial
      exact (sub_le_self _ (Real.sqrt_nonneg _)).trans hf

end LabelledTrees
