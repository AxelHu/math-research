import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Two inequalities for the local dimension proof. The posterior support
can be strictly smaller than the set of prefixes hitting a ball. The
comparison is in probability under the posterior, not pointwise.
-/

namespace ResonantClocks
open scoped Classical

variable {A B : Type*} [Fintype A]

/-- A block label with large posterior surprise relative to the ball
mass has small conditional probability. This allows zero prior and
posterior masses, including empty bad events. -/
theorem posterior_tail (p q : A → ℝ) (M T : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hM : 0 < M)
    (hit : ∑ a ∈ Finset.univ.filter (fun i => 0 < q i), p a ≤ M) :
    T * ∑ a ∈ Finset.univ.filter (fun i => 0 < q i ∧ T * M * q i < p i), q a ≤ 1 := by
  let S := Finset.univ.filter (fun i => 0 < q i ∧ T * M * q i < p i)
  have sub : S ⊆ Finset.univ.filter (fun i => 0 < q i) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
  have hs : ∑ a ∈ S, T * M * q a ≤ M :=
    (Finset.sum_le_sum (fun a (ha : a ∈ S) => (Finset.mem_filter.mp ha).2.2.le)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => hp a)).trans hit)
  rw [← Finset.mul_sum] at hs
  apply le_of_mul_le_mul_right _ hM
  rw [one_mul, mul_right_comm]
  exact hs

/-- The local list charge for one step of an arbitrary prefix tree:
weight each allowed branch by the reciprocal probability of its label.
The number of branches of a fixed label is irrelevant. -/
theorem charge_labels [Fintype B] (p : A → ℝ) (L : A → B)
    (w : A → ℝ) (allowed : Finset B)
    (hp : ∀ a, 0 ≤ p a) (hw : ∀ a, w a ≤ 1)
    (hmiss : ∀ a, L a ∉ allowed → w a = 0) :
    ∑ a, p a * w a / (∑ i ∈ Finset.univ.filter (fun i => L i = L a), p i)
      ≤ (allowed.card : ℝ) := by
  let M (b : B) := ∑ i ∈ Finset.univ.filter (fun i => L i = b), p i
  have hM (b : B) : 0 ≤ M b := Finset.sum_nonneg fun i _ => hp i
  have head : ∀ b ∈ allowed,
      ∑ a ∈ Finset.univ.filter (fun i => L i = b), p a * w a / M (L a) ≤ (1:ℝ) := by
    intro b _
    calc
      _ ≤ ∑ a ∈ Finset.univ.filter (fun i => L i = b), p a / M b := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hp a) (hw a)) (hM b)
      _ = M b / M b := by simp only [div_eq_mul_inv, ← Finset.sum_mul, M]
      _ ≤ 1 := by
        rcases (hM b).eq_or_lt with h|h
        · simp [← h]
        · rw [div_self h.ne']
  change ∑ a, p a * w a / M (L a) ≤ _
  rw [← Finset.sum_fiberwise Finset.univ L]
  rw [← Finset.sum_subset (Finset.subset_univ allowed) (by
    intro b _ hb
    apply Finset.sum_eq_zero
    intro a ha
    rw [hmiss a (by rwa [(Finset.mem_filter.mp ha).2])]
    simp)]
  simpa using Finset.sum_le_sum head

end ResonantClocks
