import CoordinateLaws.Table

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

/-- Binary multiplicity bins, with a bound from the total row count. -/
def bins (c : ι → ℕ) : ℕ := Nat.log 2 (∑ i, c i) + 1

def level (n : ℕ) : ℕ := Nat.log 2 n

def slice (c : ι → ℕ) (k : ℕ) (i : ι) : ℕ :=
  if level (c i) = k then c i else 0

def contribution (q : ℝ) (c : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => level (c i) = k), exp (q * log (c i))

theorem bins_pos (c : ι → ℕ) : 0 < bins c := Nat.succ_pos _

omit [Fintype ι] in
theorem slice_le (c : ι → ℕ) (k : ℕ) (i : ι) : slice c k i ≤ c i := by
  unfold slice
  split <;> simp

theorem level_lt (c : ι → ℕ) (i : ι) : level (c i) < bins c := by
  apply Nat.lt_succ_of_le
  exact Nat.log_mono_right (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem moment_by_bins (q : ℝ) (c : ι → ℕ) :
    ∑ k ∈ range (bins c), contribution q c k = moment q c := by
  exact sum_fiberwise_of_maps_to (s := univ) (g := fun i => level (c i))
    (fun i _ => mem_range.mpr (level_lt c i)) (fun i => exp (q * log (c i)))

theorem heavy_slice [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) (q : ℝ) :
    ∃ k, 0 < mass (slice c k) ∧ moment q c ≤ (bins c : ℝ) * contribution q c k := by
  obtain ⟨k, _, hk⟩ := exists_max_image (range (bins c)) (contribution q c)
    (nonempty_range_iff.mpr (bins_pos c).ne')
  have h : moment q c ≤ (bins c : ℝ) * contribution q c k := by
    rw [← moment_by_bins]
    calc
      _ ≤ ∑ _ ∈ range (bins c), contribution q c k := sum_le_sum hk
      _ = _ := by simp
  refine ⟨k, ?_, h⟩
  by_cases ht : ∃ i, level (c i) = k
  · obtain ⟨i, hi⟩ := ht
    apply mass_pos (i := i)
    simpa [slice, hi] using hc i
  · have he : contribution q c k = 0 := by
      unfold contribution
      apply sum_eq_zero
      exact fun i hi => (ht ⟨i, (mem_filter.mp hi).2⟩).elim
    rw [he, mul_zero] at h
    exact ((moment_pos q c).not_ge h).elim

theorem log_level {n : ℕ} (hn : 0 < n) :
    (level n : ℝ) * log 2 ≤ log n ∧ log n ≤ (level n : ℝ) * log 2 + log 2 := by
  have h : (2 : ℝ) ^ level n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h' : (n : ℝ) < 2 ^ (level n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) n
  constructor
  · rw [← log_pow]
    exact log_le_log (by positivity) h
  · have hu := log_le_log (by exact_mod_cast hn : (0 : ℝ) < n) h'.le
    rwa [log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hu

end CoordinateLaws
