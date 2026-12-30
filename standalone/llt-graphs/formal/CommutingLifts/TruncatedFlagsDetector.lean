module
public import CommutingLifts.TruncatedFlagsBump

/-!
# The detector on a partition between the two inner column heights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TruncatedFlags

open Finset
open scoped Classical

namespace Cut

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A top set of k rows before the outer transfer. The row of length p
is the source. The destination has length zero. -/
structure Window (l : I → ℕ) (p : ℕ) (s : Finset I) (j b : I) : Prop where
  depth : 4 ≤ p
  source : l j = p
  empty : l b = 0
  sorted : ∀ i ∈ s, ∀ a ∉ s, l a ≤ l i
  innerLeft : ∀ i ∈ s, 2 ≤ l i
  innerRight : ∀ a ∉ s, l a + 2 ≤ p

def moved (l : I → ℕ) (j b i : I) := l i - (if i = j then 1 else 0) + if i = b then 1 else 0

variable {l : I → ℕ} {p : ℕ} {s : Finset I} {j b : I} (w : Window l p s j b)
include w

omit [Fintype I] in
theorem Window.indices : j ∈ s ∧ b ∉ s ∧ j ≠ b := by
  obtain ⟨hp, hj, hb, _, h, k⟩ := w
  refine ⟨by by_contra n; have := k j n; omega, fun n => by have := h b n; omega, ?_⟩
  intro eq
  subst b
  omega

omit [Fintype I] in
theorem Window.threshold :
    ∃ θ, 0 < θ ∧ θ < moved l j b j ∧ moved l j b b < θ ∧
      (∀ i ∈ s, θ ≤ moved l j b i) ∧ (∀ i ∉ s, moved l j b i ≤ θ) := by
  obtain ⟨hj, hb, ne⟩ := w.indices
  have hp := w.depth
  obtain ⟨a, ha, least⟩ := exists_min_image s l ⟨j, hj⟩
  have ha2 := w.innerLeft a ha
  refine ⟨min (p-2) (l a), by omega, ?_, ?_, ?_, ?_⟩
  · simp only [moved, w.source, ne, ite_true, ite_false, add_zero]
    omega
  · simp only [moved, w.empty, ne.symm, ite_true, ite_false, tsub_zero, zero_add]
    omega
  · intro i hi
    have h := least i hi
    have n : i ≠ b := ne_of_mem_of_not_mem hi hb
    by_cases heq : i = j
    · subst i
      simp only [moved, w.source, ne, ite_true, ite_false]
      omega
    · simp [moved, heq, n, h]
  · intro i hi
    have low := w.sorted a ha i hi
    have ht := w.innerRight i hi
    by_cases heq : i = b
    · subst i
      simp [moved, w.empty]
      omega
    · simp only [moved, heq, ite_false, add_zero]
      omega

omit [Fintype I] in
theorem Window.sum : (∑ i ∈ s, moved l j b i) + 1 = ∑ i ∈ s, l i := by
  obtain ⟨hj, hb, ne⟩ := w.indices
  have h : ∀ i ∈ s, moved l j b i + (if i = j then 1 else 0) = l i := by
    intro i hi
    have n : i ≠ b := ne_of_mem_of_not_mem hi hb
    by_cases heq : i = j
    · subst i
      have := w.depth
      simp only [moved, w.source, ne, ite_true, ite_false, add_zero]
      omega
    · simp [moved, heq, n]
  simpa only [sum_add_distrib, sum_ite_eq', hj, ite_true] using sum_congr rfl h

theorem Window.detect (v : I → Row) (fitsY : fits v (moved l j b))
    (hk : s.card = selected v) (old first second : ℤ)
    (same : (∃ i, (v j).src i + 1 = moved l j b j) → first = old) :
    let m := ∑ i ∈ s, l i
    second * coeff (adjust v (moved l j b) b) m - first * coeff (adjust v (moved l j b) j) m =
      -(old * coeff v (m-1)) := by
  obtain ⟨θ, hp, hj, hb, high, low⟩ := w.threshold
  dsimp only
  rw [← w.sum, Nat.add_sub_cancel]
  exact consecutive v _ θ j b fitsY hp hj hb s hk high low old first second same

end Cut

end TruncatedFlags

end
end CommutingLifts
