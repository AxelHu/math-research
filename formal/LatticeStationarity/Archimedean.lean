import LatticeStationarity.Finite

/-! The expansion can be read from whichever end does not grow at
the given infinite place. Unit-modulus conjugates cost a linear factor. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] {β z : K} {n g : ℕ} {S : Finset K}

def digitBound (S : Finset K) (v : InfinitePlace K) := 1 + ∑ s ∈ S, v s

theorem digitBound_one (S : Finset K) (v : InfinitePlace K) : 1 ≤ digitBound S v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => v.1.nonneg _)

theorem digit_le (v : InfinitePlace K) {s : K} (hs : s ∈ S) : v s ≤ digitBound S v :=
  le_add_of_nonneg_of_le zero_le_one (single_le_sum (fun x _ => v.1.nonneg x) hs)

def placeBound (S : Finset K) (β : K) (v : InfinitePlace K) :=
  if v β < 1 then digitBound S v / (1 - v β) else digitBound S v

theorem placeBound_one (S : Finset K) (β : K) (v : InfinitePlace K) :
    1 ≤ placeBound S β v := by
  unfold placeBound
  split
  · rename_i h
    rw [le_div_iff₀ (sub_pos.mpr h), one_mul]
    exact (sub_le_self _ (v.1.nonneg _)).trans (digitBound_one S v)
  · exact digitBound_one _ _

theorem Cancellation.decay (h : Cancellation S β n g z)
    (v : InfinitePlace K) (hv : v β < 1) :
    v z ≤ (v β) ^ g * placeBound S β v := by
  obtain ⟨m,a,ha,he⟩ := h.right
  have hn : v (-z) = v z := v.1.map_neg _
  rw [← hn, he, map_mul, map_pow, placeBound, if_pos hv]
  exact mul_le_mul_of_nonneg_left
    (geometric_bound v.1 hv (zero_le_one.trans (digitBound_one _ _))
      (fun i hi => digit_le v (ha i hi))) (pow_nonneg (v.1.nonneg _) _)

theorem Cancellation.infinite (h : Cancellation S β n g z)
    (v : InfinitePlace K) :
    v z ≤ ((n : ℝ)+1) * placeBound S β v := by
  by_cases hv : v β < 1
  · apply (h.decay v hv).trans
    exact mul_le_mul_of_nonneg_right
      ((pow_le_one₀ (v.1.nonneg _) hv.le).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (zero_le_one.trans (placeBound_one _ _ _))
  obtain ⟨a,ha,he⟩ := h.left
  rw [he, placeBound, if_neg hv]
  have ht : v.1 β⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_gt hv)
  apply (interval_bound v.1 ht (fun i hi => digit_le v (ha i hi))).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (digitBound_one _ _))

end LatticeStationarity
