import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
For ordered finite prices and nonnegative masses, the full continuum of
stop-loss constraints against the uniform distribution is equivalent to
a quadratic condition on every prefix. The latter is used by both the
phase comparison and the certificate checker.
-/

noncomputable section
namespace SeparatedIndicators.Cubic
open Finset

def cap (c : ℝ) := c - c^2 / 2
def call (y : ℝ) := (1-y)^2 / 2
def hinge (p y : ℝ) := max (p-y) 0

def mass (m : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, m i
def price (m v : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, m i * v i
def excess (m v : ℕ → ℝ) (k : ℕ) (y : ℝ) := ∑ i ∈ range k, m i * hinge (v i) y

theorem hinge_nonneg (p y : ℝ) : 0 ≤ hinge p y := le_max_right _ _

theorem cap_tangent (c y : ℝ) : call y - (cap c - c*y) = (y-(1-c))^2/2 := by
  unfold call cap
  ring

theorem cap_iff {c W : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) :
    W ≤ cap c ↔ ∀ y : ℝ, 0 ≤ y → y ≤ 1 → W - c*y ≤ call y := by
  constructor
  · intro h y _ _
    linarith only [h, cap_tangent c y, sq_nonneg (y-(1-c))]
  · intro h
    have h' := h (1-c) (by linarith only [hu]) (by linarith only [hc])
    unfold call at h'
    unfold cap
    linarith only [h']

theorem lower_prefix {m v : ℕ → ℝ} {k n : ℕ} (hk : k ≤ n)
    (hm : ∀ i < n, 0 ≤ m i) (y : ℝ) :
    price m v k - mass m k * y ≤ excess m v n y := by
  unfold price mass excess
  rw [sum_mul, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hk) ?_)
  · apply sum_le_sum
    intro i hi
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hm i (lt_of_lt_of_le (mem_range.mp hi) hk))
  · intro i hi _
    exact mul_nonneg (hm i (mem_range.mp hi)) (hinge_nonneg _ _)

theorem prefix_cut {m v : ℕ → ℝ} {n : ℕ}
    (hv : ∀ i j, i ≤ j → j < n → v j ≤ v i) (y : ℝ) :
    ∃ k ≤ n, excess m v n y = price m v k - mass m k * y := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [excess,price,mass]⟩
  | succ n ih =>
    by_cases hy : y ≤ v n
    · refine ⟨n+1, le_rfl, ?_⟩
      unfold excess hinge price mass
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have h := hy.trans (hv i n (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.lt_succ_self n))
      rw [max_eq_left (sub_nonneg.mpr h), mul_sub]
    · obtain ⟨k,hk,he⟩ := ih (fun i j hj hjn => hv i j hj (Nat.lt_succ_of_lt hjn))
      refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
      unfold excess at he ⊢
      rw [sum_range_succ, hinge, max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)),
        mul_zero, add_zero, he]

theorem all_thresholds {m v : ℕ → ℝ} {n : ℕ}
    (hm : ∀ i < n, 0 ≤ m i) (hu : mass m n ≤ 1)
    (hv : ∀ i j, i ≤ j → j < n → v j ≤ v i) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → excess m v n y ≤ call y) ↔
      ∀ k ≤ n, price m v k ≤ cap (mass m k) := by
  have hm' : ∀ k ≤ n, 0 ≤ mass m k ∧ mass m k ≤ 1 := by
    intro k hk
    unfold mass at hu ⊢
    exact ⟨sum_nonneg (fun i hi => hm i (lt_of_lt_of_le (mem_range.mp hi) hk)),
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i hi _ => hm i (mem_range.mp hi))).trans hu⟩
  constructor
  · intro h k hk
    apply (cap_iff (hm' k hk).1 (hm' k hk).2).mpr
    intro y hy hy'
    exact (lower_prefix hk hm y).trans (h y hy hy')
  · intro h y hy hy'
    obtain ⟨k,hk,he⟩ := prefix_cut (m := m) hv y
    rw [he]
    exact (cap_iff (hm' k hk).1 (hm' k hk).2).mp (h k hk) y hy hy'

end SeparatedIndicators.Cubic
