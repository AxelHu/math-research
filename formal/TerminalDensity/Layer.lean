import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The budget on the doubled support

The layers in the paper are numbered from one. Here the first layer is
indexed by zero. The first k layers pay z, while charges on higher layers
remain in the sum of R. The finite argument does not need q > p / 2.
-/

open Finset

namespace TerminalDensity

variable {p k : ℕ} {q z : ℝ} {a B R : ℕ → ℝ}

private theorem layer_prefix_sum (hkp : k ≤ p) (c : ℝ) :
    (∑ i ∈ range p, if i < k then c else 0) = (k : ℝ) * c := by
  have hf : (range p).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hkp, h⟩⟩
  rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul]

/-- A monotone list with total above k - 1 has no zero in the first k slots. -/
theorem layer_head_pos (hkp : k ≤ p) (hlo : (k : ℝ) - 1 < q)
    (ha : ∀ i < p, a i ∈ Set.Icc (0 : ℝ) 1)
    (hs : q ≤ ∑ i ∈ range p, a i)
    (ho : ∀ i j, i ≤ j → j < p → a j ≤ a i) :
    ∀ i < k, 0 < a i := by
  intro i hi
  by_contra! hzero
  have hsum : (∑ j ∈ range p, a j) ≤ ∑ j ∈ range p, if j < i then (1 : ℝ) else 0 := by
    refine sum_le_sum fun j hj => ?_
    have hjp := mem_range.mp hj
    split
    · exact (ha j hjp).2
    · rename_i h
      exact (ho i j (le_of_not_gt h) hjp).trans hzero
  rw [layer_prefix_sum (hi.le.trans hkp), mul_one] at hsum
  have hcast : (i : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  linarith only [hs, hsum, hcast, hlo]

/-- Truncation at 1 - z loses at most z per truncated slot.
If there are at least k such slots, their retained part suffices. -/
theorem layer_truncation (hk : 1 ≤ k)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i < p, a i ∈ Set.Icc (0 : ℝ) 1)
    (hs : q ≤ ∑ i ∈ range p, a i) :
    ((k : ℝ) - 1) * (1 - z) + min (q - (k : ℝ) + 1) (1 - z) ≤
      ∑ i ∈ range p, min (a i) (1 - z) := by
  let s := (range p).filter fun i => 1 - z < a i
  have hz' : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  by_cases hcard : k ≤ s.card
  · have hsum : (∑ _i ∈ s, (1 - z)) ≤ ∑ i ∈ range p, min (a i) (1 - z) := by
      calc
        _ = ∑ i ∈ s, min (a i) (1 - z) := by
          refine sum_congr rfl fun i hi => ?_
          exact (min_eq_right (mem_filter.mp hi).2.le).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _ => le_min (ha i (mem_range.mp hi)).1 hz')
    rw [sum_const, nsmul_eq_mul] at hsum
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hz'
    linarith only [hu, hsum, min_le_right (q - (k : ℝ) + 1) (1 - z)]
  · have hsum : (∑ i ∈ range p, a i) ≤
        ∑ i ∈ range p, (min (a i) (1 - z) + if 1 - z < a i then z else 0) := by
      refine sum_le_sum fun i hi => ?_
      split
      · rename_i h
        rw [min_eq_right h.le]
        linarith only [(ha i (mem_range.mp hi)).2]
      · rename_i h
        rw [min_eq_left (le_of_not_gt h), add_zero]
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
    have hl : s.card ≤ k - 1 := Nat.le_sub_one_of_lt (lt_of_not_ge hcard)
    have hc : (s.card : ℝ) ≤ (k : ℝ) - 1 := by
      simpa only [Nat.cast_sub hk, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hl
    have hu := mul_le_mul_of_nonneg_right hc hz.1
    change (∑ i ∈ range p, a i) ≤
      (∑ i ∈ range p, min (a i) (1 - z)) + (s.card : ℝ) * z at hsum
    linarith only [hs, hsum, hu, min_le_left (q - (k : ℝ) + 1) (1 - z)]

/-- The same copy of z on a positive higher layer already belongs to R.
There is no sign assumption on the charge of a vanishing higher layer. -/
theorem layer_spending (hkp : k ≤ p)
    (ho : ∀ i < k, 0 < a i)
    (hr : ∀ i < k, R i = 0)
    (hrb : ∀ i < p, k ≤ i → R i ≤ B i)
    (hb : ∀ i < p, 0 < a i → min 1 (a i + z) ≤ B i)
    (he : ∀ i < p, k ≤ i → 0 < a i → R i = z) :
    (k : ℝ) * z + (∑ i ∈ range p, min (a i) (1 - z)) + (∑ i ∈ range p, R i)
      ≤ ∑ i ∈ range p, B i := by
  rw [← layer_prefix_sum hkp z, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hip := mem_range.mp hi
  have hpos (h : 0 < a i) : z + min (a i) (1 - z) ≤ B i := by
    apply le_trans _ (hb i hip h)
    apply le_min
    · linarith only [min_le_right (a i) (1 - z)]
    · linarith only [min_le_left (a i) (1 - z)]
  by_cases hik : i < k
  · rw [if_pos hik, hr i hik, add_zero]
    exact hpos (ho i hik)
  rw [if_neg hik, zero_add]
  have hki := le_of_not_gt hik
  by_cases h : 0 < a i
  · rw [he i hip hki h, add_comm]
    exact hpos h
  exact (add_le_of_nonpos_left ((min_le_left _ _).trans (le_of_not_gt h))).trans (hrb i hip hki)

/-- Both the sign of the surplus and the finite bound, including the full-rank case. -/
theorem layer_bound_and_reserve
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlo : (k : ℝ) - 1 < q) (hhi : q ≤ (k : ℝ))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i < p, a i ∈ Set.Icc (0 : ℝ) 1)
    (hs : q ≤ ∑ i ∈ range p, a i)
    (ho : ∀ i < k, 0 < a i)
    (hr : ∀ i < k, R i = 0)
    (hrb : ∀ i < p, k ≤ i → R i ≤ B i)
    (hb : ∀ i < p, 0 < a i → min 1 (a i + z) ≤ B i)
    (he : ∀ i < p, k ≤ i → 0 < a i → R i = z) :
    0 ≤ min ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z)) ∧
    (∑ i ∈ range p, B i) - (p : ℝ) / 2 - (∑ i ∈ range p, R i) ≥
      ((k : ℝ) - (p : ℝ) / 2) * z + (q - (p : ℝ) / 2) * (1 - z) +
      min ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z)) := by
  constructor
  · exact le_min (mul_nonneg (by linarith only [hlo]) hz.1)
      (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hz.2))
  have hcost := layer_spending hkp ho hr hrb hb he
  have hclip := layer_truncation hk hz ha hs
  rcases le_total (q - (k : ℝ) + 1) (1 - z) with h | h
  · rw [min_eq_left h] at hclip
    linarith only [hcost, hclip,
      min_le_left ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z))]
  · rw [min_eq_right h] at hclip
    linarith only [hcost, hclip,
      min_le_right ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z))]

/-- The order-free version, assuming only positivity on the first k layers. -/
theorem layer_bound_of_pos
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlo : (k : ℝ) - 1 < q) (hhi : q ≤ (k : ℝ))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i < p, a i ∈ Set.Icc (0 : ℝ) 1)
    (hs : q ≤ ∑ i ∈ range p, a i)
    (ho : ∀ i < k, 0 < a i)
    (hr : ∀ i < k, R i = 0)
    (hrb : ∀ i < p, k ≤ i → R i ≤ B i)
    (hb : ∀ i < p, 0 < a i → min 1 (a i + z) ≤ B i)
    (he : ∀ i < p, k ≤ i → 0 < a i → R i = z) :
    (∑ i ∈ range p, B i) - (p : ℝ) / 2 - (∑ i ∈ range p, R i) ≥
      ((k : ℝ) - (p : ℝ) / 2) * z + (q - (p : ℝ) / 2) * (1 - z) +
      min ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z)) :=
  (layer_bound_and_reserve hk hkp hlo hhi hz ha hs ho hr hrb hb he).2

/-- The ordered version for the simultaneous limiting input on doubled support. -/
theorem layer_bound
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlo : (k : ℝ) - 1 < q) (hhi : q ≤ (k : ℝ))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i < p, a i ∈ Set.Icc (0 : ℝ) 1)
    (hs : q ≤ ∑ i ∈ range p, a i)
    (ho : ∀ i j, i ≤ j → j < p → a j ≤ a i)
    (hr : ∀ i < k, R i = 0)
    (hrb : ∀ i < p, k ≤ i → R i ≤ B i)
    (hb : ∀ i < p, 0 < a i → min 1 (a i + z) ≤ B i)
    (he : ∀ i < p, k ≤ i → 0 < a i → R i = z) :
    (∑ i ∈ range p, B i) - (p : ℝ) / 2 - (∑ i ∈ range p, R i) ≥
      ((k : ℝ) - (p : ℝ) / 2) * z + (q - (p : ℝ) / 2) * (1 - z) +
      min ((q - (k : ℝ) + 1) * z) (((k : ℝ) - q) * (1 - z)) :=
  layer_bound_of_pos hk hkp hlo hhi hz ha hs (layer_head_pos hkp hlo ha hs ho) hr hrb hb he

end TerminalDensity
