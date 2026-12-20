import DependentRotations.Chain

/-!
Pair adjacent jumps. The two jumps with their input frozen at the left
endpoint combine exactly. The error uses only the first input step of
each pair, so its total energy does not exceed that of the partition.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E]

theorem weighted_sq (u v : E) {a : ℝ} (ha : 0 ≤ a) :
    a * ‖u + v‖ ^ 2 ≤ (a+1) * ‖u‖ ^ 2 + a*(a+1) * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  refine (mul_le_mul_of_nonneg_left h ha).trans ?_
  nlinarith only [sq_nonneg (‖u‖ - a * ‖v‖)]

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
variable {N : ℕ} {P : ℕ → E →L[𝕜] E}

def jump (P : ℕ → E →L[𝕜] E) (x : ℕ → E) (i j : ℕ) : ℝ :=
  ‖P j (x i) - P i (x i)‖ ^ 2

theorem Chain.pair (hp : Chain N P) {a : ℝ} (ha : 0 ≤ a)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ N) (x : ℕ → E) :
    a * (jump P x i j + jump P x j k) ≤
      (a+1) * jump P x i k + a*(a+1) * ‖x j - x i‖ ^ 2 := by
  let L := P k - P j
  have h := weighted_sq (L (x i)) (L (x j - x i)) ha
  rw [← map_add, add_sub_cancel] at h
  have hg : ‖L (x j - x i)‖^2 ≤ ‖x j - x i‖^2 := hp.gap j k hjk hk _
  have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg (by positivity)) _)
  simp only [L, ContinuousLinearMap.sub_apply] at h'
  unfold jump
  rw [← hp.split i j k hij hjk hk]
  linarith only [h', sq_nonneg (‖P j (x i) - P i (x i)‖)]

def jumpSum (P : ℕ → E →L[𝕜] E) (x : ℕ → E) (t : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, jump P x (t i) (t (i+1))

theorem Chain.pair_sum (hp : Chain N P) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {t : ℕ → ℕ} (ht : Monotone t) (hm : t (2*m) ≤ N) (x : ℕ → E) :
    a * jumpSum P x t (2*m) ≤
      (a+1) * jumpSum P x (fun i => t (2*i)) m +
        a*(a+1) * energy (x ∘ t) (2*m) := by
  unfold jumpSum energy
  rw [sum_pairs _ m, sum_pairs (fun j => ‖(x ∘ t) (j+1) - (x ∘ t) j‖^2) m]
  rw [mul_add (a*(a+1)), ← add_assoc, add_right_comm]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  have hi' := mem_range.mp hi
  have h₁ : t (2*i) ≤ t (2*i+1) := ht (by omega)
  have h₂ : t (2*i+1) ≤ t (2*i+1+1) := ht (by omega)
  have h₃ : t (2*i+1+1) ≤ N := (ht (by omega : 2*i+1+1 ≤ 2*m)).trans hm
  simp only [Function.comp_apply, Nat.mul_succ, show 2*i+2 = 2*i+1+1 by omega]
  refine (hp.pair ha h₁ h₂ h₃ x).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)) _

end DependentRotations
