import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Real.Archimedean

/-! # An elementary visit bound from separated finite orbit segments -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def sparse (s : Finset ℕ) (L : ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + L ≤ j

theorem sparse_count {s : Finset ℕ} {N L : ℕ} (hL : 0 < L)
    (hs : s ⊆ range N) (h : sparse s L) :
    s.card ≤ N / L + 1 := by
  have capture : s.image (· / L) ⊆ range (N / L + 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (le_of_lt (mem_range.mp (hs hi)))))
  have increasing (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i < j) :
      i / L < j / L := by
    have less : (i + L) / L ≤ j / L := Nat.div_le_div_right (h i hi j hj hij)
    rwa [Nat.add_div_right _ hL] at less
  have unique : Set.InjOn (· / L) (s : Set ℕ) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((increasing i hi j hj h').ne eq).elim
    · exact h'
    · exact ((increasing j hj i hi h').ne eq.symm).elim
  simpa only [card_image_of_injOn unique, card_range] using card_le_card capture

variable {X : Type*} [MetricSpace X]

def separated (z : ℕ → X) : Prop :=
  ∀ L : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ i j : ℕ, i < j → j < i + L → 2*r ≤ dist (z i) (z j)

def visits (z : ℕ → X) (N : ℕ) (S : Set X) : Finset ℕ :=
  (range N).filter (fun i => z i ∈ S)

theorem visit_rate (z : ℕ → X) (h : separated z) {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ (y : X) (N : ℕ),
      ((visits z N (Metric.ball y r)).card : ℝ) ≤ e * N + 1 := by
  obtain ⟨L, hL⟩ := exists_nat_one_div_lt he
  obtain ⟨r, hr, step⟩ := h (L+1)
  refine ⟨r, hr, fun y N => ?_⟩
  let s := visits z N (Metric.ball y r)
  have sp : sparse s (L+1) := by
    intro i hi j hj hij
    by_contra! h'
    have ai : dist (z i) y < r := Metric.mem_ball.mp (mem_filter.mp hi).2
    have aj : dist (z j) y < r := Metric.mem_ball.mp (mem_filter.mp hj).2
    linarith [step i j hij h', dist_triangle_right (z i) (z j) y]
  have c := sparse_count (Nat.succ_pos L) (filter_subset _ (range N)) sp
  have c' : (s.card:ℝ) ≤ ((N / (L+1) : ℕ):ℝ) + 1 := by exact_mod_cast c
  refine c'.trans (add_le_add_left ?_ 1)
  have a : ((N/(L+1) : ℕ):ℝ) * ((L:ℝ)+1) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (L+1)
  have b : (1:ℝ) ≤ e*(L+1) :=
    (div_lt_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hL |>.le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)+1)
  nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) N)]

end Normality
