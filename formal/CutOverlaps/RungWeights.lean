import CutOverlaps.OddsResolution

/-! Geometric comparison weights on the integer
scale clock. They are truncated only on the early side. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

def ratio (s k : ℕ) := (2:ℝ)^s/(2:ℝ)^k

def cap (B s k : ℕ) := if s ≤ k+B then ratio s k else 0

theorem positive (s k : ℕ) : 0 < ratio s k := by unfold ratio; positivity

theorem diagonal (s : ℕ) : ratio s s = 1 := div_self (by positivity)

theorem next (s k : ℕ) : ratio (s+1) k = 2*ratio s k := by
  rw [ratio,ratio,pow_succ]
  ring

theorem product (s t k : ℕ) : ratio s t * ratio t k = ratio s k := by
  unfold ratio
  field_simp

theorem cap_nn (B s k : ℕ) : 0 ≤ cap B s k := by
  unfold cap
  split <;> [exact (positive s k).le;exact le_rfl]

theorem row (n : ℕ) : ∑ j ∈ range n, (2:ℝ)^j ≤ (2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

theorem bill (S : Finset ℕ) (n k : ℕ) :
    ∑ s ∈ S, (if s < n then ratio s k else 0) ≤ ratio n k := by
  rw [←sum_filter]
  have sub : S.filter (· < n) ⊆ range n :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  refine (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => (positive s k).le)).trans ?_
  unfold ratio
  rw [←sum_div]
  exact div_le_div_of_nonneg_right (row n) (by positivity)

theorem cap_sum (S : Finset ℕ) (B k : ℕ) :
    ∑ s ∈ S, cap B s k ≤ (2:ℝ)^(B+1) := by
  have h := bill S (k+B+1) k
  simp only [Nat.lt_succ_iff] at h
  refine h.trans_eq ?_
  rw [ratio,add_assoc,pow_add]
  field_simp

end CutOverlaps.Dictionary.Transfer
