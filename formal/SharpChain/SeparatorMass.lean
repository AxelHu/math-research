import SharpChain.Levels
import SharpChain.Replacement
import Mathlib.Tactic.Linarith

/-! Weighted tests for two or more common neighbors. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} {s : Finset α} {w : α → ℝ}

/-- Total mass of a finite set with one largest point removed. -/
def restWeight (w : α → ℝ) (s : Finset α) : ℝ :=
  (∑ y ∈ s, w y) - peak w s

def TwoAt (s : Finset α) (R : α → Prop) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ R x ∧ R y

theorem peak_nonneg_on (hw : ∀ y ∈ s, 0 ≤ w y) : 0 ≤ peak w s := by
  obtain ⟨t, ht, _, hp⟩ := peak_selection w s
  rw [← hp]
  exact Finset.sum_nonneg fun y hy => hw y (ht hy)

theorem twoAt_of_rest {R : α → Prop} {f : α → ℝ}
    (hw : ∀ y ∈ s, 0 ≤ w y) (hf : ∀ y ∈ s, 0 ≤ f y)
    (hc : ∀ y ∈ s, ¬ R y → w y ≤ f y)
    (h : ∑ y ∈ s, f y < restWeight w s) : TwoAt s R := by
  by_contra hn
  have hu : ∑ y ∈ s with R y, w y ≤ peak w s := by
    by_cases hs : (s.filter R).Nonempty
    · obtain ⟨x, hx⟩ := hs
      have he : s.filter R = {x} := by
        ext y
        rw [Finset.mem_singleton]
        refine ⟨fun hy => ?_, fun e => e.symm ▸ hx⟩
        obtain ⟨hyS, hyR⟩ := Finset.mem_filter.mp hy
        obtain ⟨hxS, hxR⟩ := Finset.mem_filter.mp hx
        exact Classical.byContradiction fun hxy => hn ⟨y, hyS, x, hxS, hxy, hyR, hxR⟩
      rw [he, Finset.sum_singleton]
      exact le_peak (Finset.mem_filter.mp hx).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact peak_nonneg_on hw
  have he : ∑ y ∈ s, w y ≤ (∑ y ∈ s with R y, w y) + ∑ y ∈ s, f y := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases hR : R y
    · rw [if_pos hR]
      exact le_add_of_nonneg_right (hf y hy)
    · rw [if_neg hR, zero_add]
      exact hc y hy hR
  unfold restWeight at h
  linarith only [h, he, hu]

theorem twoAt_of_pos (hw : ∀ y ∈ s, 0 ≤ w y) (h : 0 < restWeight w s) :
    TwoAt s (fun _ => True) :=
  twoAt_of_rest (f := fun _ => 0) hw (fun _ _ => le_rfl)
    (fun _ _ hn => (hn trivial).elim) (by simpa using h)

variable [PartialOrder α]

def comparableAt (x y : α) : Prop := y ≤ x ∨ x ≤ y

def miss (w : α → ℝ) (x y : α) : ℝ :=
  if ¬ y ≤ x ∧ ¬ x ≤ y then w y else 0

theorem miss_nonneg (x : α) {y : α} (hw : 0 ≤ w y) : 0 ≤ miss w x y := by
  unfold miss
  split
  · exact hw
  · exact le_rfl

theorem miss_eq {x y : α} (h : ¬ comparableAt x y) : miss w x y = w y :=
  if_pos ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩

theorem sum_miss (s : Finset α) (w : α → ℝ) (x : α) :
    ∑ y ∈ s, miss w x y = chainConflict s w x := by
  rw [chainConflict, Finset.sum_filter]
  rfl

theorem twoAt_conflict (x : α) (hw : ∀ y ∈ s, 0 ≤ w y)
    (h : chainConflict s w x < restWeight w s) :
    TwoAt s (comparableAt x) :=
  twoAt_of_rest (f := miss w x) hw (fun _ hy => miss_nonneg x (hw _ hy))
    (fun _ _ hn => (miss_eq hn).ge) (by rwa [sum_miss])

theorem twoAt_triple (x y z : α) (hw : ∀ a ∈ s, 0 ≤ w a)
    (h : chainConflict s w x + chainConflict s w y + chainConflict s w z <
      restWeight w s) :
    TwoAt s (fun a => comparableAt x a ∧ comparableAt y a ∧ comparableAt z a) := by
  refine twoAt_of_rest (f := fun a => miss w x a + miss w y a + miss w z a) hw
    (fun _ ha => add_nonneg (add_nonneg (miss_nonneg x (hw _ ha))
      (miss_nonneg y (hw _ ha))) (miss_nonneg z (hw _ ha))) ?_ ?_
  · intro a ha hn
    have hx := miss_nonneg x (hw a ha)
    have hy := miss_nonneg y (hw a ha)
    have hz := miss_nonneg z (hw a ha)
    by_cases h1 : comparableAt x a
    · by_cases h2 : comparableAt y a
      · have h3 : ¬ comparableAt z a := fun h3 => hn ⟨h1,h2,h3⟩
        linarith only [hx,hy,miss_eq (w := w) h3]
      · linarith only [hx,hz,miss_eq (w := w) h2]
    · linarith only [hy,hz,miss_eq (w := w) h1]
  · rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_miss, sum_miss, sum_miss]

end SharpChain
