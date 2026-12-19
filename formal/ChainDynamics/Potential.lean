import ChainDynamics.Layer
import ChainDynamics.Balance
import Mathlib.Tactic.Positivity

/-! A bounded nonnegative test vanishing on any specified chain. Its
one-step drop is at least half the probability of incomparability. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open Finset MeasureTheory

def tentSum (d : ℕ) : ℕ := ∑ j ∈ range (d + 1), min j (d - j)

theorem tentSum_succ_succ (d : ℕ) : tentSum (d + 2) = tentSum d + (d + 1) := by
  unfold tentSum
  calc
    _ = ∑ j ∈ range (d + 1), min (j + 1) (d + 2 - (j + 1)) := by
      rw [sum_range_succ, sum_range_succ']
      simp
    _ = ∑ j ∈ range (d + 1), (min j (d - j) + 1) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      omega
    _ = _ := by simp [sum_add_distrib]

theorem tentSum_bound : ∀ d : ℕ, 4 * tentSum d ≤ d ^ 2
  | 0 => by decide
  | 1 => by decide
  | d + 2 => by
    rw [tentSum_succ_succ]
    nlinarith [tentSum_bound d]

theorem tentSum_lower : ∀ d : ℕ, d ^ 2 ≤ 4 * tentSum d + 1
  | 0 => by decide
  | 1 => by decide
  | d + 2 => by
    rw [tentSum_succ_succ]
    nlinarith [tentSum_lower d]

theorem tentSum_exact (d : ℕ) : tentSum d = d ^ 2 / 4 := by
  have hlo := tentSum_lower d
  have hhi := tentSum_bound d
  omega

namespace Dimension

variable {X : Type*} [Lattice X] [MeasurableSpace X] [OrderTop X]
    (D : Dimension X) (op : Operations X) {s : Finset X}

include op in
/-- A shifted rank cutoff is at least as submodular as the cutoff itself. -/
theorem gap_layer (hd : Measurable D.dim) (ho : Ordered (s : Set X)) (j : ℕ) :
    ∃ g : X → ℝ, j ≤ D.dim ⊤ →
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ ((min j (D.dim ⊤ - j) : ℕ) : ℝ)) ∧
      (∀ x ∈ s, g x = 0) ∧ (∀ z, change g z ≤ change (D.cut j) z) := by
  by_cases hj : j ≤ D.dim ⊤
  · obtain ⟨H, he⟩ := D.interpolation op hd ho hj
    have hg := D.gap_properties H he hj
    refine ⟨fun x => D.cut j x - H.val x, fun _ => ⟨(D.cut_measurable hd j).sub H.measurable,
      fun x => (hg x).1, fun x => (hg x).2.1, fun x hx => (hg x).2.2 hx, ?_⟩⟩
    intro z
    unfold change
    linarith only [H.super z.1 z.2]
  · exact ⟨fun _ => 0, fun h => (hj h).elim⟩

include op in
theorem chain_potential (hd : Measurable D.dim) (ho : Ordered (s : Set X)) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ (tentSum (D.dim ⊤) : ℝ)) ∧ (∀ x ∈ s, f x = 0) ∧
      (∀ z, bit (crossings X) z ≤ -change f z) := by
  classical
  let d := D.dim ⊤
  let t := range (d + 1)
  let g : ℕ → X → ℝ := fun j => Classical.choose (D.gap_layer op hd ho j)
  have hg (j : ℕ) (hj : j ∈ t) :
      Measurable (g j) ∧ (∀ x, 0 ≤ g j x) ∧ (∀ x, g j x ≤ ((min j (d - j) : ℕ) : ℝ)) ∧
      (∀ x ∈ s, g j x = 0) ∧ (∀ z, change (g j) z ≤ change (D.cut j) z) :=
    Classical.choose_spec (D.gap_layer op hd ho j) (Nat.le_of_lt_succ (mem_range.mp hj))
  let f : X → ℝ := fun x => ∑ j ∈ t, g j x
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum t fun j hj => (hg j hj).1
  · exact fun x => sum_nonneg fun j hj => (hg j hj).2.1 x
  · intro x
    have h₁ : f x ≤ ∑ j ∈ t, ((min j (d - j) : ℕ) : ℝ) :=
      sum_le_sum fun j hj => (hg j hj).2.2.1 x
    have he : (tentSum d : ℝ) = ∑ j ∈ t, ((min j (d - j) : ℕ) : ℝ) := by
      unfold tentSum t
      rw [Nat.cast_sum]
    exact h₁.trans_eq he.symm
  · exact fun x hx => sum_eq_zero fun j hj => (hg j hj).2.2.2.1 x hx
  · intro z
    have he : -change f z = ∑ j ∈ t, -change (g j) z := by
      simp only [change, f, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [he]
    have hbound (j : ℕ) (hj : j ∈ t) : -change (D.cut j) z ≤ -change (g j) z :=
      neg_le_neg ((hg j hj).2.2.2.2 z)
    have hnn (j : ℕ) (hj : j ∈ t) : 0 ≤ -change (g j) z :=
      (neg_nonneg.mpr (sub_nonpos.mpr (D.cut_submodular j z.1 z.2))).trans (hbound j hj)
    by_cases hz : z ∈ crossings X
    · let k := min (D.dim z.1) (D.dim z.2)
      have hk : k ∈ t := mem_range.mpr (Nat.lt_succ_of_le
        ((min_le_left _ _).trans (D.strict.monotone le_top)))
      have hc : change (D.cut k) z ≤ -1 := D.cut_strict hz
      rw [bit, Set.indicator_of_mem hz]
      apply le_trans _ (single_le_sum hnn hk)
      linarith only [hc, hbound k hk]
    · rw [bit, Set.indicator_of_notMem hz]
      exact sum_nonneg hnn

end Dimension

end AnalyticSpectrum.Uncross
