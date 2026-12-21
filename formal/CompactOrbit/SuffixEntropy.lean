import CompactOrbit.RateGap

/-!
# Appending an independent suffix cannot decrease the exact reading entropy

For each fixed suffix, a full reading pulls back to at most one prefix
reading. The resulting subprobability estimate gives the entropy comparison
via the scalar logarithm inequality. No invariance of Q is needed.
-/

noncomputable section
open scoped Classical

namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Blocks I E)

private theorem suffix_surjective (m : ℕ) (v : LetterWord I m) :
    Function.Surjective (b.word m v) := by
  induction m with
  | zero => exact Function.surjective_id
  | succ m ih =>
    intro x
    obtain ⟨y, hy⟩ := ih (Fin.tail v) ((b.linear (v 0)).symm (x - b.shift (v 0)))
    refine ⟨y, ?_⟩
    rw [word, Function.comp_apply, hy, step, LinearEquiv.apply_symm_apply, sub_add_cancel]

private theorem suffix_witness (n m : ℕ) (u : LetterWord I n) (v : LetterWord I m) :
    ∃ w, b.word (m+n) w = b.word n u ∘ b.word m v := by
  induction n with
  | zero => exact ⟨v, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (Fin.tail u)
    refine ⟨joinLetter (u 0) w, ?_⟩
    change b.word (m+n+1) (joinLetter (u 0) w) = _
    rw [word_join, hw]
    rfl

variable [FiniteDimensional ℝ E] (Q : Submodule ℝ E)

private theorem suffix_cancel (m : ℕ) (v : LetterWord I m) (f g : E → E) :
    reading Q (f ∘ b.word m v) = reading Q (g ∘ b.word m v) ↔
    reading Q f = reading Q g := by
  constructor
  · intro h
    funext x
    obtain ⟨y, rfl⟩ := b.suffix_surjective m v x
    exact congrFun h y
  · intro h
    exact congrArg (fun r : E → E => r ∘ b.word m v) h

/-- Mass of a full reading, evaluated on any affine map. -/
def mapMass (l : ℕ) (f : E → E) : ℝ :=
  ∑ w, if reading Q (b.word l w) = reading Q f then b.prob l w else 0

private theorem mapMass_pos (n m : ℕ) (u : LetterWord I n) (v : LetterWord I m) :
    0 < b.mapMass Q (m+n) (b.word n u ∘ b.word m v) := by
  obtain ⟨w, hw⟩ := b.suffix_witness n m u v
  rw [← hw]
  exact b.pool_pos Q _ w

/-- A fixed target contributes its weight once, or zero if it has no preimage. -/
private theorem suffix_fiber_le (n m : ℕ) (v : LetterWord I m) (w : LetterWord I (m+n)) :
    ∑ u, b.prob n u / pool (b.prob n) (b.word n) Q u *
        (if reading Q (b.word (m+n) w) = reading Q (b.word n u ∘ b.word m v)
         then b.prob (m+n) w else 0) ≤ b.prob (m+n) w := by
  by_cases h : ∃ z, reading Q (b.word (m+n) w) = reading Q (b.word n z ∘ b.word m v)
  · obtain ⟨z, hz⟩ := h
    let p := pool (b.prob n) (b.word n) Q z
    have hp : 0 < p := b.pool_pos Q n z
    apply le_of_eq
    calc
      _ = (∑ u, if reading Q (b.word n u) = reading Q (b.word n z)
                    then b.prob n u else 0) / p * b.prob (m+n) w := by
        rw [Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        simp only [hz, b.suffix_cancel Q m v]
        by_cases hu : reading Q (b.word n u) = reading Q (b.word n z)
        · have he : pool (b.prob n) (b.word n) Q u = p := by
            simp only [p, pool, hu]
          rw [if_pos hu.symm, if_pos hu, he]
        · rw [if_neg (Ne.symm hu), if_neg hu, mul_zero, zero_div, zero_mul]
      _ = _ := by
        change p / p * _ = _
        rw [div_self hp.ne', one_mul]
  · push Not at h
    simp only [if_neg (h _), mul_zero, Finset.sum_const_zero]
    exact (b.prob_pos _ _).le

private theorem suffix_ratio_le (n m : ℕ) (v : LetterWord I m) :
    ∑ u, b.prob n u * (b.mapMass Q (m+n) (b.word n u ∘ b.word m v) /
      pool (b.prob n) (b.word n) Q u) ≤ 1 := by
  calc
    _ = ∑ w, ∑ u, b.prob n u / pool (b.prob n) (b.word n) Q u *
        (if reading Q (b.word (m+n) w) = reading Q (b.word n u ∘ b.word m v)
         then b.prob (m+n) w else 0) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (LetterWord I (m+n))))]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, mapMass]
      ring
    _ ≤ ∑ w, b.prob (m+n) w :=
      Finset.sum_le_sum fun w _ => b.suffix_fiber_le Q n m v w
    _ = 1 := b.prob_sum _

private theorem suffix_fixed_le (n m : ℕ) (v : LetterWord I m) :
    entropy (b.prob n) (b.word n) Q ≤
      ∑ u, b.prob n u * -Real.log (b.mapMass Q (m+n) (b.word n u ∘ b.word m v)) := by
  let P := pool (b.prob n) (b.word n) Q
  let F := fun u => b.mapMass Q (m+n) (b.word n u ∘ b.word m v)
  calc
    _ ≤ ∑ u, (b.prob n u * -Real.log (F u) + b.prob n u * (F u / P u) - b.prob n u) := by
      apply Finset.sum_le_sum
      intro u _
      have hp : 0 < P u := b.pool_pos Q n u
      have hf : 0 < F u := b.mapMass_pos Q n m u v
      have h := Real.log_le_sub_one_of_pos (div_pos hf hp)
      rw [Real.log_div hf.ne' hp.ne'] at h
      change b.prob n u * -Real.log (P u) ≤ _
      linarith only [mul_le_mul_of_nonneg_left h (b.prob_pos n u).le]
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, b.prob_sum]
      exact sub_le_iff_le_add.mpr (add_le_add_right (b.suffix_ratio_le Q n m v) _)

/-- The exact projected map entropy cannot decrease when m independent
letters are appended on the right. This includes either length zero. -/
theorem suffix_entropy_le (n m : ℕ) :
    entropy (b.prob n) (b.word n) Q ≤
      entropy (b.prob (m+n)) (b.word (m+n)) Q := by
  let φ := fun f => -Real.log (b.mapMass Q (m+n) f)
  calc
    _ = ∑ v, b.prob m v * entropy (b.prob n) (b.word n) Q := by
      rw [← Finset.sum_mul, b.prob_sum, one_mul]
    _ ≤ ∑ v, b.prob m v * ∑ u, b.prob n u * φ (b.word n u ∘ b.word m v) :=
      Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (b.suffix_fixed_le Q n m v) (b.prob_pos m v).le
    _ = ∑ w, b.prob (m+n) w * φ (b.word (m+n) w) := by
      rw [b.split_sum n m φ]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
    _ = _ := rfl

end CompactOrbit.Blocks
