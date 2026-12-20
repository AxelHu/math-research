import OptimalGrids.Alignment
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Boundary contacts under consecutive shifts. -/

noncomputable section

namespace OptimalGrids

open Finset

def contact (ρ ε : ℝ) (j : ℕ) := ∃ z : ℤ, |ρ*j-z| ≤ ε

theorem contact_separation {ρ ε : ℝ} {n i j b : ℕ}
    (hs : ∀ l < n, ∀ m < n, l ≠ m → ∀ z : ℤ, 2*ε < |ρ*((l:ℝ)-m)-z|)
    (hi : i<n) (hj : j<n)
    (h : contact ρ ε (b+i)) (k : contact ρ ε (b+j)) : i=j := by
  by_contra hne
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  have hh := hs i hi j hj hne (x-y)
  push_cast at hx hy hh
  rcases abs_le.mp hx with ⟨h₁,h₂⟩
  rcases abs_le.mp hy with ⟨h₃,h₄⟩
  exact hh.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem contact_budget {ρ ε α : ℝ} {n : ℕ}
    (hs : ∀ l < n, ∀ m < n, l ≠ m → ∀ z : ℤ, 2*ε < |ρ*((l:ℝ)-m)-z|)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hit : ℕ → ℕ → ℝ)
    (hn : ∀ i < n, ∀ b ∈ s, hit i b ≤ 1)
    (hc : ∀ i < n, ∀ b ∈ s, hit i b ≠ 0 → contact ρ ε (b+i))
    (hl : ∀ i < n, α ≤ ∑ b ∈ s, w b * hit i b) :
    n * α ≤ ∑ b ∈ s, w b := by
  have hcap (b : ℕ) (hb : b ∈ s) : (∑ i ∈ range n, hit i b) ≤ 1 := by
    by_cases h : ∃ i < n, hit i b ≠ 0
    · obtain ⟨i,hi,he⟩ := h
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · exact hn i hi b hb
      intro j hj hne
      by_contra hbad
      exact hne (contact_separation hs (mem_range.mp hj) hi
        (hc j (mem_range.mp hj) b hb hbad) (hc i hi b hb he))
    push Not at h
    rw [sum_eq_zero (fun i hi => h i (mem_range.mp hi))]
    norm_num
  have h := sum_le_sum (s := range n) fun i hi => hl i (mem_range.mp hi)
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h
  refine h.trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hw b hb) (hcap b hb)

end OptimalGrids
