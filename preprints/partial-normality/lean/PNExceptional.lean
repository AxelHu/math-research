import PNSpacing
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite covers of a countable set with prescribed return frequencies -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

variable {X : Type*} [MetricSpace X]

theorem budget (e : ℝ) (N : ℕ) :
    (∑ j ∈ range N, e * ((1:ℝ)/2)^(j+1)) = e*(1-((1:ℝ)/2)^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem sum_budget (s : Finset ℕ) {e : ℝ} (he : 0 ≤ e) :
    (∑ j ∈ s, e * ((1:ℝ)/2)^(j+1)) ≤ e := by
  obtain ⟨N,hN⟩ := s.bddAbove
  have inc : s ⊆ range (N+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (hN hx))
  refine (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => by positivity)).trans ?_
  rw [budget]
  exact mul_le_of_le_one_right he (sub_le_self _ (by positivity))

omit [MetricSpace X] in
theorem visit_union (z : ℕ → X) (N : ℕ) (U : ℕ → Set X) (s : Finset ℕ) :
    (visits z N (⋃ j ∈ s, U j)).card ≤ ∑ j ∈ s, (visits z N (U j)).card := by
  have hs : visits z N (⋃ j ∈ s, U j) ⊆ s.biUnion (fun j => visits z N (U j)) := by
    intro i hi
    obtain ⟨hiN, hiU⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hij⟩ := Set.mem_iUnion₂.mp hiU
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hiN,hij⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

/-- The finite subcover depends on the compact exceptional set and on
the budget. It is independent of the length of the orbit segment. -/
theorem exceptional (z : ℕ → X) (h : separated z)
    {S : Set X} (hS : IsCompact S) (y : ℕ → X) (hy : S ⊆ Set.range y)
    {e : ℝ} (he : 0 < e) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ ∃ C : ℕ, ∀ N : ℕ,
      ((visits z N U).card : ℝ) ≤ e * N + C := by
  choose r hr hrate using fun k : ℕ =>
    visit_rate z h (by positivity : 0 < e * ((1:ℝ)/2)^(k+1))
  let V := fun k => Metric.ball (y k) (r k)
  have cover : S ⊆ ⋃ k, V k := by
    intro x hx
    obtain ⟨k,rfl⟩ := hy hx
    exact Set.mem_iUnion.mpr ⟨k,Metric.mem_ball_self (hr k)⟩
  obtain ⟨s, sub⟩ := hS.elim_finite_subcover V (fun _ => Metric.isOpen_ball) cover
  refine ⟨⋃ k ∈ s, V k, isOpen_biUnion (fun _ _ => Metric.isOpen_ball), sub, s.card, ?_⟩
  intro N
  have u := Nat.cast_le (α := ℝ) |>.mpr (visit_union z N V s)
  rw [Nat.cast_sum] at u
  refine u.trans ((sum_le_sum (fun i _ => hrate i (y i) N)).trans ?_)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (sum_budget s he.le)
    (Nat.cast_nonneg N)) _

end Normality
