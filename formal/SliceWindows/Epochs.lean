import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Counting short windows

The index of this sequence is the resolution epoch. The values may repeat,
may be out of order and need not come from a monotone window schedule.
The two criteria are expressed using real exponential weights.
-/

open Finset Filter Topology

noncomputable section

namespace SliceWindows

def Admissible (b : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → Summable fun j => Real.exp (-a * b j)

/-- Every finite subset of a sublevel has cardinality at most
a constant times the displayed exponential. -/
def Thin (b : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (s : Finset ℕ), (∀ j ∈ s, b j ≤ m) →
      (s.card : ℝ) ≤ C * Real.exp (a * m)

/-- A bound on exact level sets is already sufficient. -/
def LevelThin (b : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (s : Finset ℕ), (∀ j ∈ s, b j = m) →
      (s.card : ℝ) ≤ C * Real.exp (a * m)

variable {b : ℕ → ℕ}

theorem Admissible.thin (h : Admissible b) : Thin b := by
  intro a ha
  have ht := h a ha
  refine ⟨∑' j, Real.exp (-a * b j), tsum_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  intro m s hs
  have hd : (s.card : ℝ) * Real.exp (-a * m) ≤ ∑' j, Real.exp (-a * b j) := by
    calc
      _ = ∑ _j ∈ s, Real.exp (-a * m) := by simp
      _ ≤ ∑ j ∈ s, Real.exp (-a * b j) := by
        refine sum_le_sum ?_
        intro j hj
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast hs j hj) (neg_nonpos.mpr ha.le)
      _ ≤ _ := ht.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hd
  exact (div_le_iff₀ (Real.exp_pos _)).mp hd

theorem LevelThin.admissible (h : LevelThin b) : Admissible b := by
  intro a ha
  obtain ⟨C, hC, hc⟩ := h (a/2) (by linarith)
  have hg : Summable (fun m : ℕ => C * Real.exp (-(a/2)) ^ m) := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  apply summable_of_sum_le (c := ∑' m : ℕ, C * Real.exp (-(a/2)) ^ m)
    (fun _ => (Real.exp_pos _).le)
  intro s
  have hs : ∀ j ∈ s, b j ∈ s.image b :=
    fun j hj => mem_image_of_mem b hj
  rw [← sum_fiberwise_of_maps_to hs]
  refine le_trans (b := ∑ m ∈ s.image b, C * Real.exp (-(a/2)) ^ m) ?_
    (hg.sum_le_tsum _ (fun _ _ => by positivity))
  apply sum_le_sum
  intro m _
  let t := s.filter (fun j => b j = m)
  have ht : ∀ j ∈ t, b j = m := fun j hj => (mem_filter.mp hj).2
  calc
    _ = ∑ _j ∈ t, Real.exp (-a * m) := by
      refine sum_congr rfl ?_
      intro j hj
      rw [ht j hj]
    _ = (t.card : ℝ) * Real.exp (-a * m) := by simp
    _ ≤ (C * Real.exp (a/2 * m)) * Real.exp (-a * m) :=
      mul_le_mul_of_nonneg_right (hc m t ht) (Real.exp_pos _).le
    _ = C * Real.exp (-(a/2)) ^ m := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring

theorem Thin.levelThin (h : Thin b) : LevelThin b := by
  intro a ha
  obtain ⟨C, hC, hc⟩ := h a ha
  exact ⟨C, hC, fun m s hs => hc m s fun j hj => (hs j hj).le⟩

theorem Thin.admissible (h : Thin b) : Admissible b :=
  h.levelThin.admissible

theorem admissible_iff_levelThin (b : ℕ → ℕ) : Admissible b ↔ LevelThin b :=
  ⟨fun h => h.thin.levelThin, LevelThin.admissible⟩

theorem admissible_iff_thin (b : ℕ → ℕ) : Admissible b ↔ Thin b :=
  ⟨Admissible.thin, Thin.admissible⟩

end SliceWindows
