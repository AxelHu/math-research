import AtomicProfiles.Capacity

/-! Normalize finite candidate masses without increasing any component. -/

noncomputable section
namespace AtomicProfiles
open Finset

lemma divided_sum (s : Finset ℕ) (f : ℕ → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv, sum_mul]

lemma clipped_allocation (N : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Summable p ∧
      (∀ i, N ≤ i → p i = 0) ∧ (∀ i, p i ≤ a i) ∧
      ∑' i, p i = min 1 (∑ i ∈ range N, a i) := by
  let v := ∑ i ∈ range N, a i
  let d := max 1 v
  have hd : 1 ≤ d := le_max_left _ _
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let p : ℕ → ℝ := fun i => if i < N then a i / d else 0
  have hp (i) : 0 ≤ p i := by
    unfold p
    split
    · exact div_nonneg (ha i) hd'.le
    · exact le_rfl
  have htail (i) (hi : N ≤ i) : p i = 0 := if_neg hi.not_gt
  have hs (i) (hi : i ∉ range N) : p i = 0 := htail i (by simpa using hi)
  refine ⟨p, hp, summable_of_ne_finset_zero hs, htail, ?_, ?_⟩
  · intro i
    unfold p
    split
    · exact div_le_self (ha i) hd
    · exact ha i
  · rw [tsum_eq_sum hs]
    have he : ∑ i ∈ range N, p i = v / d := by
      unfold v
      rw [divided_sum]
      exact sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
    rw [he]
    change v / max 1 v = min 1 v
    rcases le_total v 1 with h|h
    · rw [max_eq_left h, min_eq_right h, div_one]
    · rw [max_eq_right h, min_eq_left h, div_self (zero_lt_one.trans_le h).ne']

end AtomicProfiles
