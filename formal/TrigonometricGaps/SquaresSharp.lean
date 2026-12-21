import TrigonometricGaps.PairCriterion
import TrigonometricGaps.Squares

/-!
# Opposite-pair estimates for consecutive squares

The ordered list is used to apply the real-frequency theorem. The bounds
are stated for the original finite set of integer squares. An optimal dual
law for the whole set still annihilates every ordered prefix.
-/

noncomputable section

namespace TrigonometricGaps.Squares

variable {N K j : ℕ}

/-- The first j+1 frequencies, in increasing order. -/
def ordered (N j : ℕ) (i : Fin (j + 1)) : ℝ := ((N : ℝ) + i.val) ^ 2

theorem ordered_strictMono (N j : ℕ) : StrictMono (ordered N j) := by
  intro r s hrs
  have h : (r.val : ℝ) < s.val := by exact_mod_cast Fin.lt_def.mp hrs
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith)

theorem ordered_pos (hN : 1 ≤ N) (i : Fin (j + 1)) : 0 < ordered N j i := by
  unfold ordered
  positivity

/-- The exact defect from the endpoint sum. -/
theorem pair_deficit (N j : ℕ) (i : Fin (j + 1)) :
    (N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2 - (ordered N j i + ordered N j i.rev) =
      2 * (i.val : ℝ) * i.rev.val := by
  have he : (j : ℝ) = (i.val : ℝ) + i.rev.val := by
    exact_mod_cast (show j = i.val + i.rev.val by rw [Fin.val_rev]; omega)
  unfold ordered
  rw [he]
  ring

theorem subrange (N : ℕ) (hj : j ≤ K) :
    Set.range (ordered N j) ⊆ Set.range (spectrum (block N K)) := by
  rintro _ ⟨i, rfl⟩
  have hi : i.val ≤ K := (Nat.le_of_lt_succ i.isLt).trans hj
  have hmem : (N + i.val) ^ 2 ∈ block N K := mem_block.mpr ⟨i.val, hi, rfl⟩
  exact ⟨⟨_,hmem⟩, by simp [spectrum, ordered]⟩

theorem ordered_le (hN : 1 ≤ N) (hj : j ≤ K) :
    Dual.M (ordered N j) ≤ Dual.M (spectrum (block N K)) := by
  letI := (nonempty_block N K).to_subtype
  exact Pairs.mono (ordered_pos hN) (spectrum_pos (subset_block hN K)) (subrange N hj)

private theorem ordered_estimate (hN : 1 ≤ N) (j : ℕ) :
    ((j : ℝ) + 1) / ((N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2) ≤ Dual.M (ordered N j) ∧
      (2 ≤ j → ((j : ℝ) + 1) / ((N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2) <
        Dual.M (ordered N j)) := by
  have hle (i : Fin (j + 1)) :
      ordered N j i + ordered N j i.rev ≤ (N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2 :=
    sub_nonneg.mp ((pair_deficit N j i).symm ▸ (by positivity :
      0 ≤ 2 * (i.val : ℝ) * i.rev.val))
  have hp := Pairs.estimate (ordered_strictMono N j) (ordered_pos hN) hle
  rw [Nat.cast_add, Nat.cast_one] at hp
  refine ⟨hp.1, fun hj => lt_of_le_of_ne hp.1 ?_⟩
  intro he
  let i : Fin (j + 1) := ⟨1, by omega⟩
  have hi : 0 < i.val := Nat.zero_lt_one
  have hr : 0 < i.rev.val := by rw [Fin.val_rev]; change 0 < j + 1 - (1 + 1); omega
  have hstrict : 0 < 2 * (i.val : ℝ) * i.rev.val := by positivity
  rw [← pair_deficit N j i, (hp.2.mp he.symm).1 i, sub_self] at hstrict
  exact lt_irrefl _ hstrict

/-- A prefix of any length gives a lower bound for the entire spectrum. -/
theorem pair_lower (hN : 1 ≤ N) (hj : j ≤ K) :
    ((j : ℝ) + 1) / ((N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2) ≤
      Dual.M (spectrum (block N K)) :=
  (ordered_estimate hN j).1.trans (ordered_le hN hj)

/-- As soon as the prefix contains an interior index, its bound is strict. -/
theorem pair_strict (hN : 1 ≤ N) (hj : j ≤ K) (hj2 : 2 ≤ j) :
    ((j : ℝ) + 1) / ((N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2) <
      Dual.M (spectrum (block N K)) :=
  ((ordered_estimate hN j).2 hj2).trans_le (ordered_le hN hj)

/-- The finite maximum in the square-frequency theorem. -/
def maxPrefix (N K : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
    fun j => ((j : ℝ) + 1) / ((N : ℝ) ^ 2 + ((N : ℝ) + j) ^ 2)

theorem prefix_max (hN : 1 ≤ N) (K : ℕ) :
    ((min K N : ℕ) + 1 : ℝ) / (5 * (N : ℝ) ^ 2) ≤ maxPrefix N K ∧
      maxPrefix N K ≤ Dual.M (spectrum (block N K)) := by
  unfold maxPrefix
  constructor
  · have hmem : min K N ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left K N))
    refine le_trans ?_ (Finset.le_sup' _ hmem)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hj : ((min K N : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_right K N
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) + (min K N : ℕ))
      (by linarith : (N : ℝ) + (min K N : ℕ) ≤ 2 * N) 2
    linarith
  · apply Finset.sup'_le
    intro j hj
    exact pair_lower hN (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- Uniform bounds for all block sizes, including a single frequency. -/
theorem sharp_bounds (hN : 1 ≤ N) (K : ℕ) :
    ((min K N : ℕ) + 1 : ℝ) / (5 * (N : ℝ) ^ 2) ≤ Dual.M (spectrum (block N K)) ∧
    Dual.M (spectrum (block N K)) ≤
      (1 / 2 : ℝ) * min (((K : ℝ) + 1) / (N : ℝ) ^ 2) (1 / (N : ℝ) ^ 2 + 1 / N) := by
  obtain ⟨hl, hm⟩ := prefix_max hN K
  exact ⟨hl.trans hm, upper hN K⟩

/-- The explicit two-term estimate as a ratio to (K+1)/(2N²).
The finite inequalities need no growth condition on K. -/
theorem ratio_bounds (hN : 1 ≤ N) (K : ℕ) :
    1 - (K : ℝ) / N ≤ Dual.M (spectrum (block N K)) / (((K : ℝ) + 1) / (2 * (N : ℝ) ^ 2)) ∧
    Dual.M (spectrum (block N K)) / (((K : ℝ) + 1) / (2 * (N : ℝ) ^ 2)) ≤
      1 - (K : ℝ) / N + 3 * ((K : ℝ) / N) ^ 2 := by
  have hp : 0 < ((K : ℝ) + 1) / (2 * (N : ℝ) ^ 2) := by positivity
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · refine le_trans ?_ (pair_lower hN (le_refl K))
    field_simp
    linarith [show 0 ≤ (K : ℝ) ^ 2 * ((N : ℝ) + K) by positivity]
  · exact (upper_quadratic hN K).trans_eq (mul_comm _ _)

end TrigonometricGaps.Squares
