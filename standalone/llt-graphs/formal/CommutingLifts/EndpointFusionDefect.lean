module
public import CommutingLifts.EndpointFusionColumns

/-!
# Dimension losses of successive odd strings and the reduced row
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Strata

/-- A list of positive column lengths lowers the dimension by at least
twice the excess over the number of columns. A height of at least three
increases this lower bound by two. -/
theorem endpoint (n : ℕ) (h : ℕ → ℕ)
    (hpos : ∀ i ∈ range n, 0 < h i) :
    let N := ∑ i ∈ range n, (h i : ℤ)
    let C := ∑ i ∈ range n, (h i : ℤ)^2
    2*(N-n)+(if 0 < n ∧ 3 ≤ h 0 then 2 else 0) ≤ C-N := by
  have hp : ∀ i ∈ range n, 2*((h i : ℤ)-1) +
      (if i = 0 ∧ 3 ≤ h 0 then 2 else 0) ≤ (h i : ℤ)^2-h i := by
    intro i hi
    have h₀ : (1 : ℤ) ≤ h i := by exact_mod_cast hpos i hi
    split
    next h₁ =>
      rcases h₁ with ⟨rfl, ha⟩
      have h₂ : 3 ≤ (h 0 : ℤ) := by omega
      nlinarith
    next =>
      rcases eq_or_lt_of_le h₀ with h₁ | h₁
      · rw [← h₁]
        norm_num
      have h₂ : 2 ≤ (h i : ℤ) := by omega
      nlinarith
  have hs := sum_le_sum (s := range n) hp
  have he : (∑ i ∈ range n, (if i = 0 ∧ 3 ≤ h 0 then (2 : ℤ) else 0)) =
      if 0 < n ∧ 3 ≤ h 0 then 2 else 0 := by
    by_cases ht : 3 ≤ h 0 <;> simp [ht]
  simp only [sum_add_distrib, he, ← mul_sum, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one] at hs
  exact hs

/-- Twice the chain loss written using the even centralizer at each step. -/
def loss (r p : ℕ) (a evenDim : ℕ → ℤ) : ℤ :=
  2*(a 0-r) + ∑ i ∈ range p, 2*(evenDim i-a i-4)

theorem telescope (r p : ℕ) (a l evenDim : ℕ → ℤ)
    (hc : ∀ i ∈ range p, 2*evenDim i = l i + 4) :
    loss r p a evenDim = a 0 - r + a p - r - 4*p +
      ∑ i ∈ range p, (l i - a i - a (i+1)) := by
  have he : ∀ i ∈ range p, 2*(evenDim i-a i-4) =
      (a (i+1)-a i)-4+(l i-a i-a (i+1)) := by
    intro i hi
    linarith [hc i hi]
  unfold loss
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, sum_range_sub, sum_const,
    card_range, nsmul_eq_mul]
  ring

theorem bound (r p δ α : ℕ) (a l evenDim : ℕ → ℤ) (extra : ℤ)
    (hc : ∀ i ∈ range p, 2*evenDim i = l i + 4)
    (hs : ∀ i ∈ range p, a i + a (i+1) ≤ l i)
    (left : 2*(δ : ℤ) ≤ a 0 - r)
    (right : 2*((p : ℤ)+α)+extra ≤ a p - (r+2*(p : ℤ))) :
    2*((δ : ℤ)+α)+extra ≤ loss r p a evenDim := by
  rw [telescope r p a l evenDim hc]
  have hn : 0 ≤ ∑ i ∈ range p, (l i - a i - a (i+1)) :=
    sum_nonneg fun i hi => by linarith [hs i hi]
  linarith

/-- Both the ordinary incidence complex and its surviving periodic row
use this bound. In the latter row the initial deficits are positive. -/
theorem incidence (r d e a b : ℕ) (D E : ℤ)
    (hd : 2*((d : ℤ)+a) ≤ D) (he : 2*((e : ℤ)+b) ≤ E) :
    2*((r : ℤ)+d+e) ≤ D+E+2*((r-a-b : ℕ) : ℤ) := by
  omega

theorem reduced (r d e a b : ℕ) (D E : ℤ)
    (hr : 2 ≤ r) (hd : 2*((d : ℤ)+a) ≤ D) (he : 2*((e : ℤ)+b) ≤ E)
    (h₁ : 1 ≤ d) (h₂ : 1 ≤ e) :
    2*((r-2 : ℕ) : ℤ) ≤ D+E+2*((r-a-b : ℕ) : ℤ)-8 := by
  have h := incidence r d e a b D E hd he
  omega

end Strata

end EndpointFusion

end
end CommutingLifts
