import EntropySubgroups.Section.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Homogeneous entropy on a finite tail

The mass need not be one. We use a difference of entropy sums so that
a tail of mass zero has entropy zero without normalizing it.
-/

noncomputable section
open Finset Real EntropySubgroups.Section

namespace PrimeEntropy.Tail

variable {α : Type*} [Fintype α]

/-- Total mass times the entropy of the normalized law. -/
def Φ (A : α → ℝ) : ℝ :=
  (∑ i, negMulLog (A i)) - negMulLog (∑ i, A i)

/-- Combine the two tails with the opposite leading masses. -/
def blend (a b : ℝ) (T U : α → ℝ) (i : α) : ℝ :=
  b * T i + a * U i

/-- The gain from mixing the two tails. -/
def J (a b : ℝ) (T U : α → ℝ) : ℝ :=
  Φ (blend a b T U) - b * Φ T - a * Φ U

theorem Φ_scale (c : ℝ) (A : α → ℝ) :
    Φ (fun i => c * A i) = c * Φ A := by
  rw [Φ, Φ, ← mul_sum, negMulLog_mul]
  simp_rw [negMulLog_mul c, sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

theorem Φ_eq_H {P : α → ℝ} (hP : IsLaw P) : Φ P = H P := by
  rw [Φ, hP.2, negMulLog_def, H]
  simp [neg_mul, mul_neg]

theorem sum_blend (a b : ℝ) (T U : α → ℝ) :
    (∑ i, blend a b T U i) = b * (∑ i, T i) + a * (∑ i, U i) := by
  simp only [blend, sum_add_distrib, ← mul_sum]

/-- A cap on all atom masses controls the entropy even if some vanish. -/
theorem cap_le_Φ {A : α → ℝ} {M : ℝ} (hA : ∀ i, 0 ≤ A i) (hM : 0 < M)
    (hcap : ∀ i, A i ≤ M) :
    (∑ i, A i) * log ((∑ i, A i) / M) ≤ Φ A := by
  have hbound (i : α) : A i * (-log M) ≤ negMulLog (A i) := by
    rcases (hA i).eq_or_lt with hi | hi
    · simp [← hi]
    change A i * (-log M) ≤ -A i * log (A i)
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hi (hcap i))) hi.le
  have h := sum_le_sum (s := univ) fun i _ => hbound i
  rw [← sum_mul] at h
  unfold Φ
  by_cases hm : (∑ i, A i) = 0
  · simpa [hm] using h
  rw [log_div hm hM.ne', show negMulLog (∑ i, A i) = -(∑ i, A i) * log (∑ i, A i) by rfl]
  linarith only [h]

/-- A tail with zero mass contributes neither entropy nor mixing gain. -/
theorem zero_of_sum_zero {A : α → ℝ} (hA : ∀ i, 0 ≤ A i) (hz : (∑ i, A i) = 0) :
    ∀ i, A i = 0 :=
  fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hA j)).mp hz i (mem_univ _)

theorem J_zero_left {T : α → ℝ} (hT : ∀ i, T i = 0) (a b : ℝ) (U : α → ℝ) :
    J a b T U = 0 := by
  have hz : Φ T = 0 := by simp [Φ, hT]
  have hm : blend a b T U = fun i => a * U i := by funext i; simp [blend, hT]
  rw [J, hz, hm, Φ_scale]
  ring

theorem J_zero_right {U : α → ℝ} (hU : ∀ i, U i = 0) (a b : ℝ) (T : α → ℝ) :
    J a b T U = 0 := by
  have hz : Φ U = 0 := by simp [Φ, hU]
  have hm : blend a b T U = fun i => b * T i := by funext i; simp [blend, hU]
  rw [J, hz, hm, Φ_scale]
  ring

end PrimeEntropy.Tail
