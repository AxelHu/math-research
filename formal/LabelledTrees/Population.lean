import LabelledTrees.Counts

/-!
# Explicit generating functions for both finite population laws

These estimates use the actual binomial transition probabilities.
The probability of an address being occupied is read at argument 0.
-/

namespace LabelledTrees

open Finset

theorem ordinary_pgf (M n : ℕ) (u : ℝ) :
    ordinary M (1 / M) n (fun j ↦ (1 + u)^j) = 1 + (binomialStep M)^[n] u := by
  induction n generalizing u with
  | zero => simp [ordinary]
  | succ n ih =>
    rw [ordinary, Function.iterate_succ_apply, ← ih]
    apply congrArg (ordinary M (1 / M) n)
    ext z
    rw [binomial_pgf, pow_mul, binomialStep, show 1 / (M : ℝ) * u = u / M by ring]
    simp

theorem others_deriv {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (u : ℝ) :
    HasDerivAt ((binomialStep M)^[n])
      (others M (1 / M) n (fun j ↦ (1 + u)^j)) u := by
  induction n generalizing u with
  | zero => simpa [others] using hasDerivAt_id u
  | succ n ih =>
    have he : others M (1 / M) (n + 1) (fun j ↦ (1 + u)^j) =
        others M (1 / M) n (fun j ↦ (1 + binomialStep M u)^j) * binomialSlope M u := by
      rw [others, mul_comm, ← others_mul]
      apply congrArg (others M (1 / M) n)
      ext z
      rw [binomial_pgf, pow_add, pow_mul, binomialStep, binomialSlope,
        show 1 / (M : ℝ) * u = u / M by ring, mul_comm]
      simp
    rw [Function.iterate_succ, he]
    exact (ih (binomialStep M u)).comp u (binomial_deriv hM u)

theorem tagged_pgf {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (u : ℝ) :
    others M (1 / M) n (fun j ↦ (1 + u)^(j+1)) = spinePolynomial M n u := by
  unfold spinePolynomial
  rw [(others_deriv hM n u).deriv, ← others_mul]
  simp only [pow_succ']

/-- The same explicit comparison for a count with one distinguished
path and for the size-biased ordinary count. -/
theorem tagged_bounds {M n : ℕ} (hM : 2 ≤ M) {u : ℝ} (hu : 0 ≤ u)
    (hn : n * varianceHalf M * u < 1) :
    let a := varianceHalf M
    let b := a / (1 + 2 * a * (u / (1 - n * a * u)))
    let E := others M (1 / M) n (fun j ↦ (1 + u)^(j+1))
    (1 + u) / (1 - n * b * u)^2 ≤ E ∧ E ≤ (1 + u) / (1 - n * a * u)^2 ∧
      E = ordinary M (1 / M) n (fun j ↦ (j : ℝ) * (1 + u)^j) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  dsimp only
  rw [bias_identity hM, tagged_pgf hM]
  have he : (M : ℝ) * (1 / M) = 1 := by field_simp
  rw [he, one_pow, one_mul]
  exact ⟨(spine_bounds hM hu hn).1, (spine_bounds hM hu hn).2, rfl⟩

end LabelledTrees
