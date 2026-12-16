import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Finite inequalities for the one-exception tree argument and the two
changes of scale at wild stars. This is not a formalization of the
geometric inputs, the search or the arithmetic corollary.
-/
namespace QuinticZooms
open Finset

variable {I : Type*} (s : Finset I)

/-- With only one cluster allowed the full two points per incidence,
every vertex must attain its extremal value. The tree identity has
already canceled the number of clusters. -/
theorem tight (active other root deg n : ℤ)
    (ha : 2*n ≤ active) (hb : other ≤ 2*n - 2*deg)
    (hr : root ≤ 2*deg) (hs : active = other + root) :
    active = 2*n ∧ other = 2*n - 2*deg ∧ root = 2*deg := by
  omega

theorem all_tight (f g : I → ℤ)
    (h : ∀ i ∈ s, f i ≤ g i)
    (he : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  by_contra hc
  have hlt : ∑ i ∈ s, f i < ∑ i ∈ s, g i :=
    sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) hc⟩
  omega

theorem incoming (a r b e : ℤ) (p q : I → ℤ)
    (ha : 3 ≤ a) (hr : 1 ≤ r) (he : 1 ≤ e)
    (hzero : ∀ i ∈ s, p i < q i)
    (hd : a*r ≤ b + ∑ i ∈ s, p i)
    (hR : e-1 + ∑ i ∈ s, (q i-1) ≤ 2*r-2) :
    a ≤ b ∧ (a-2)*r+1+e ≤ b := by
  have h : ∑ i ∈ s, p i ≤ ∑ i ∈ s, (q i-1) :=
    sum_le_sum fun i hi ↦ Int.le_sub_one_of_lt (hzero i hi)
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ r-1 by omega)]

theorem one_bad_cluster (u v : ℤ) (h : u + v ≤ 12) (hu : 7 ≤ u) : v < 7 := by
  omega

/-- At infinity in the first rescaling, the normal order k is at
least 4*l in each simple direction of f. -/
theorem double_direction (k l : ℤ)
    (h : 2*k ≥ 4*l+k ∨ 2*k ≥ 8*l) : 4*l ≤ k := by
  omega

theorem triple_direction (k l : ℤ) (hl : 1 ≤ l)
    (h : 3*k ≥ 4*l+2*k ∨ 3*k ≥ 8*l+k ∨ 3*k ≥ 11*l) :
    11*l ≤ 3*k := by omega

theorem one_center_loss (k l : ℤ) (hl : 1 ≤ l)
    (h : 4*l ≤ k ∨ 11*l ≤ 3*k) : 2*l ≤ k-1 := by omega

/-- Riemann-Hurwitz rules out the first type of component. -/
theorem one_center_impossible (k l : I → ℤ) (d m : ℤ)
    (hl : ∀ i ∈ s, 1 ≤ l i)
    (hn : ∀ i ∈ s, 4*l i ≤ k i ∨ 11*l i ≤ 3*k i)
    (hd : ∑ i ∈ s, l i = d) (hm : m ≤ d)
    (hR : ∑ i ∈ s, (k i-1) ≤ 2*m-2) : False := by
  have h : ∑ i ∈ s, 2*l i ≤ ∑ i ∈ s, (k i-1) :=
    sum_le_sum fun i hi ↦ one_center_loss _ _ (hl i hi) (hn i hi)
  rw [← mul_sum, hd] at h
  omega

theorem two_center_orders (k l : ℤ) (hl : 1 ≤ l)
    (h : 3*k ≥ 4*l+k ∨ 3*k ≥ 7*l) :
    2*l ≤ k ∧ l ≤ k-1 := by omega

/-- After dropping at most two extra radial factors, the simple
directions still make up at least half the degree. -/
theorem two_centers_impossible (a b m cost : ℤ)
    (hc : (a = 4 ∧ b = 3) ∨ (2 ≤ a ∧ b ≤ 2))
    (hl : 3*a + b ≤ cost) (hm : m ≤ a+b)
    (hR : cost ≤ 2*m-2) : False := by omega

/-- A weight-five coefficient cannot be visible at its own center:
at the opposite center the same monomial has weight two. -/
theorem first_scale (u ε : ℤ) (hε : 0 < ε) (h : 4*ε ≤ u) :
    ε < u := by omega

/-- Orders are in a common integral normalization. The three cases
are terms containing zero, one or two factors from T,U. -/
theorem line_scale (u D ε ν j : ℤ)
    (hε : 0 < ε) (he : D = 7*ε) (hn : D = 3*ν)
    (h : (j = 0 ∧ 5*ε < u) ∨ (j = 1 ∧ 4*ε < u) ∨ (j = 2 ∧ 4*ε < u)) :
    2*ν < u + j*ν := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp <;> omega

theorem branch_orders : ¬ (3:ℤ) ∣ -4 ∧ ¬ (3:ℤ) ∣ -1 ∧ ¬ (3:ℤ) ∣ 5 := by
  decide

theorem last_genus (g : ℤ) (h : 2*g-2 = 3*(-2) + 3*(3-1)) :
    g = 1 := by omega

end QuinticZooms
