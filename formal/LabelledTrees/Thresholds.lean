import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite stopping thresholds for the divergent series

A trial uncovers a score of at least x with conditional probability
at least c x^(-κ). A successful stop costs at most L n / x. Thresholds
are deterministic before the experiment starts.
-/

namespace LabelledTrees

open Finset

noncomputable section

/-- The scale drops even when the exponent is less than one. -/
theorem power_loss {z t : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) (ht : 0 < t) :
    min t 1 * z ≤ 1 - (1 - z) ^ t := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    have := rpow_one_add_le_one_add_mul_self (s := -z) (by linarith) ht.le h
    rw [← sub_eq_add_neg] at this
    linarith
  · rw [min_eq_right h, one_mul]
    have := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hz1) (sub_le_self _ hz) h
    rw [Real.rpow_one] at this
    linarith

/-- Raw threshold corresponding to remaining mass b. -/
def level (δ L b : ℝ) : ℝ := L * Real.sqrt b / δ

theorem level_balance {δ L b : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hb : 0 < b) (κ : ℝ) :
    b ^ (κ / 2) * level δ L b ^ (-κ) = δ ^ κ * L ^ (-κ) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha : 0 < level δ L b := by unfold level; positivity
  have he : Real.sqrt b ^ κ = b ^ (κ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
    ring_nf
  rw [Real.rpow_neg ha.le, level, Real.div_rpow (by positivity) hδ.le,
      Real.mul_rpow hL.le hs.le, he, Real.rpow_neg hL.le]
  field_simp

theorem prob_small {κ c x : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc' : c < 1)
    (hx : 1 < x) : 0 < c * x ^ (-κ) ∧ c * x ^ (-κ) < 1 := by
  have hp : 0 < x := by linarith
  refine ⟨by positivity, ?_⟩
  have ht := Real.rpow_lt_one_of_one_lt_of_neg hx (neg_neg_of_pos hκ)
  exact (mul_lt_of_lt_one_right hc ht).trans hc'

/-- Potential drop reckoned in terms of the original series. -/
theorem potential_drop {κ c δ L b : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hc' : c < 1) (hδ : 0 < δ) (hL : 0 < L) (hb : 0 < b)
    (hx : 1 < level δ L b) :
    min (κ / 2) 1 * c * δ ^ κ * L ^ (-κ) ≤ b ^ (κ / 2) -
       (b * (1 - c * level δ L b ^ (-κ))) ^ (κ / 2) := by
  obtain ⟨hz, hz1⟩ := prob_small hκ hc hc' hx
  have ht := power_loss hz.le hz1 (half_pos hκ)
  rw [Real.mul_rpow hb.le (sub_nonneg.mpr hz1.le)]
  calc
    _ = b ^ (κ / 2) * (min (κ / 2) 1 * (c * level δ L b ^ (-κ))) := by
      rw [mul_assoc (min _ _ * c), ← level_balance hδ hL hb κ]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ b ^ (κ / 2) by positivity)
      linarith

/-- Deterministic upper bound for the probability of entering trial n. -/
def budget (κ c δ : ℝ) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let b := budget κ c δ L n
    let x := level δ (L n) b
    if x ≤ 1 then 0 else b * (1 - c * x ^ (-κ))

def threshold (κ c δ : ℝ) (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  level δ (L n) (budget κ c δ L n)

theorem budget_step (κ c δ : ℝ) (L : ℕ → ℝ) (n : ℕ)
    (h : 1 < threshold κ c δ L n) :
    budget κ c δ L (n + 1) = budget κ c δ L n *
      (1 - c * threshold κ c δ L n ^ (-κ)) := by
  rw [budget]
  exact if_neg h.not_ge

theorem budget_pos {κ c δ : ℝ} {L : ℕ → ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) {n : ℕ} (h : ∀ i < n, 1 < threshold κ c δ L i) :
    0 < budget κ c δ L n := by
  induction n with
  | zero => simpa only [budget] using zero_lt_one' ℝ
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    rw [budget_step κ c δ L n hn]
    exact mul_pos (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)))
      (sub_pos.mpr (prob_small hκ hc hc' hn).2)

/-- A finite horizon exists for every δ, with no rate of divergence assumed. -/
theorem terminal {κ c δ : ℝ} {L : ℕ → ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) (hL : ∀ n, 0 < L n)
    (hdiv : ¬Summable (fun n ↦ L n ^ (-κ))) :
    ∃ n, threshold κ c δ L n ≤ 1 ∧ ∀ i < n, 1 < threshold κ c δ L i := by
  have hex : ∃ n, threshold κ c δ L n ≤ 1 := by
    by_contra! h
    have hp : ∀ i, 0 < budget κ c δ L i := fun i ↦
      budget_pos hκ hc hc' (fun j _ ↦ h j)
    let B := min (κ / 2) 1 * c * δ ^ κ
    have hB : 0 < B := by unfold B; positivity
    apply hdiv
    apply summable_of_sum_range_le (c := 1 / B) (fun i ↦ Real.rpow_nonneg (hL i).le _)
    intro n
    rw [le_div_iff₀ hB, mul_comm, mul_sum]
    let V (i : ℕ) := budget κ c δ L i ^ (κ / 2)
    calc
      _ ≤ ∑ i ∈ range n, (V i - V (i + 1)) := by
        apply sum_le_sum
        intro i _
        unfold V
        rw [budget_step κ c δ L i (h i)]
        exact potential_drop hκ hc hc' hδ (hL i) (hp i) (h i)
      _ ≤ 1 := by
        rw [sum_range_sub']
        have hv : 0 ≤ V n := Real.rpow_nonneg (hp n).le _
        have h0 : V 0 = 1 := by unfold V; rw [budget, Real.one_rpow]
        linarith
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ lt_of_not_ge (Nat.find_min hex hi)⟩

end

end LabelledTrees
