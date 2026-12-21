import CompactOrbit.RowTransport
import CompactOrbit.SuffixEntropy

/-!
# Reading an affine word across a cut

At a fixed prefix the pullback row space is the orthogonal complement
of the pulled-back kernel. Its suffix entropy is sufficient. We sum on
spellings, using a lower bound on the pooled probability of each reading.
-/

noncomputable section
open scoped Classical
namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Blocks I E)

/-- Entropy of the whole projected affine map at deterministic time n. -/
abbrev readEntropy (Q : Submodule ℝ E) (n : ℕ) : ℝ :=
  entropy (b.prob n) (b.word n) Q

theorem readEntropy_nonneg (Q : Submodule ℝ E) (n : ℕ) :
    0 ≤ b.readEntropy Q n := by
  apply Finset.sum_nonneg
  intro u _
  have h : pool (b.prob n) (b.word n) Q u ≤ 1 := by
    calc
      _ ≤ ∑ v, b.prob n v := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs
        · exact le_rfl
        · exact (b.prob_pos n v).le
      _ = 1 := b.prob_sum n
  exact mul_nonneg (b.prob_pos n u).le (neg_nonneg.mpr
    (Real.log_nonpos (b.pool_pos Q n u).le h))

theorem mapMass_comp (Q : Submodule ℝ E) {m n : ℕ}
    (u : LetterWord I m) (v : LetterWord I n) :
    pool (b.prob m) (b.word m) Q u *
        pool (b.prob n) (b.word n) (pullRow (b.wordLinear m u) Q) v ≤
      b.mapMass Q (n+m) (b.word m u ∘ b.word n v) := by
  let φ := fun (f : E → E) =>
    if reading Q f = reading Q (b.word m u ∘ b.word n v) then (1 : ℝ) else 0
  have hs : b.mapMass Q (n+m) (b.word m u ∘ b.word n v) =
      ∑ a, b.prob m a * ∑ z, b.prob n z * φ (b.word m a ∘ b.word n z) := by
    rw [← b.split_sum m n φ]
    simp only [mapMass, φ, mul_ite, mul_one, mul_zero]
  rw [hs, pool, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with ha
  · apply mul_le_mul_of_nonneg_left _ (b.prob_pos m a).le
    apply Finset.sum_le_sum
    intro z _
    split_ifs with hz
    · simp only [φ, if_pos (b.prefix_match Q u ha hz), mul_one, le_refl]
    · exact mul_nonneg (b.prob_pos n z).le (by unfold φ; split <;> norm_num)
  · rw [zero_mul]
    exact mul_nonneg (b.prob_pos m a).le (Finset.sum_nonneg fun z _ =>
      mul_nonneg (b.prob_pos n z).le (by unfold φ; split <;> norm_num))

/-- Exact affine output entropy is subadditive after averaging over
the row spaces seen from the prefix. -/
theorem prefix_entropy_le (Q : Submodule ℝ E) (m n : ℕ) :
    b.readEntropy Q (n+m) ≤ b.readEntropy Q m +
      ∑ u, b.prob m u * b.readEntropy (pullRow (b.wordLinear m u) Q) n := by
  let φ := fun f => -Real.log (b.mapMass Q (n+m) f)
  calc
    _ = ∑ u, b.prob m u * ∑ v, b.prob n v * φ (b.word m u ∘ b.word n v) :=
      b.split_sum m n φ
    _ ≤ ∑ u, b.prob m u * (-Real.log (pool (b.prob m) (b.word m) Q u) +
        b.readEntropy (pullRow (b.wordLinear m u) Q) n) := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (b.prob_pos m u).le
      let P := pullRow (b.wordLinear m u) Q
      let c := pool (b.prob m) (b.word m) Q u
      calc
        _ ≤ ∑ v, b.prob n v * (-Real.log c +
            -Real.log (pool (b.prob n) (b.word n) P v)) := by
          apply Finset.sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_left _ (b.prob_pos n v).le
          have hc : 0 < c := b.pool_pos Q m u
          have hv := b.pool_pos P n v
          have h := Real.log_le_log (mul_pos hc hv) (b.mapMass_comp Q u v)
          rw [Real.log_mul hc.ne' hv.ne'] at h
          simpa only [neg_add] using neg_le_neg h
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, b.prob_sum, one_mul]
          rfl
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      rfl

end CompactOrbit.Blocks
