import DependentRotations.Pair

/-!
At depth d there are d+1 groups, including the initial vector.
The weighted square inequality avoids choices of square roots or
zero denominators in the dyadic induction.
-/

noncomputable section
namespace DependentRotations
open Finset

private theorem combine {a B r s : ℝ} (ha : 0 < a) (hs : s ≤ a^2 * B)
    (hr : a*r ≤ (a+1)*s + a*(a+1)*B) : r ≤ (a+1)^2 * B := by
  apply le_of_mul_le_mul_left _ ha
  calc
    _ ≤ _ := hr
    _ ≤ (a+1)*(a^2*B) + a*(a+1)*B :=
      add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _
    _ = _ := by ring

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {N : ℕ} {P : ℕ → E →L[𝕜] E} {x : ℕ → E} {B : ℝ}

theorem Chain.dyadic_jumps (hp : Chain N P) (hx : VariationLE N x B)
    (d : ℕ) (t : ℕ → ℕ) (hz : t 0 = 0) (ht : Monotone t) (hN : t (2^d) ≤ N) :
    jumpSum P x t (2^d) ≤ ((d : ℝ)+1)^2 * B := by
  induction d generalizing t with
  | zero =>
    have h0 := hx 0 t hz ht ((ht (Nat.zero_le _)).trans hN)
    simp only [pow_zero] at hN
    simpa [jumpSum, energy, jump, hz] using
      (hp.gap (t 0) (t 1) (ht (by decide)) hN (x (t 0))).trans
        (by simpa [energy] using h0 : ‖x (t 0)‖ ^ 2 ≤ B)
  | succ d ih =>
    rw [pow_succ'] at hN
    rw [pow_succ', Nat.cast_succ]
    have heven : Monotone (fun i => t (2*i)) :=
      fun _ _ h => ht (Nat.mul_le_mul_left _ h)
    have he := ih _ (by simpa using hz) heven hN
    refine combine (by positivity) he ?_
    exact (hp.pair_sum (a := (d:ℝ)+1) (by positivity) ht hN x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hx _ t hz ht hN) (by positivity)) _)

theorem Chain.increment (hp : Chain N P) {a : ℝ} (ha : 0 ≤ a)
    {i j : ℕ} (hj : j ≤ N) (x : ℕ → E) :
    a * ‖P j (x j) - P i (x i)‖ ^ 2 ≤
      (a+1) * jump P x i j + a*(a+1) * ‖x j - x i‖ ^ 2 := by
  have h := weighted_sq (P j (x i) - P i (x i)) (P j (x j - x i)) ha
  have h' := h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (hp.contract j hj _) (by positivity)) _)
  rw [map_sub, add_comm (_ - _) (_ - _), sub_add_sub_cancel] at h'
  exact h'

theorem Chain.project_energy (hp : Chain N P) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {t : ℕ → ℕ} (ht : Monotone t) (hm : t m ≤ N) (x : ℕ → E) :
    a * energy ((fun i => P i (x i)) ∘ t) m ≤
      (a+1) * jumpSum P x t m + a*(a+1) * energy (x ∘ t) m := by
  have h0 := hp.contract (t 0) ((ht (Nat.zero_le _)).trans hm) (x (t 0))
  have hb : a * ‖P (t 0) (x (t 0))‖ ^ 2 ≤ a*(a+1) * ‖x (t 0)‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h0 ha).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg a]) (sq_nonneg _)
  unfold energy jumpSum
  rw [mul_add, mul_add (a*(a+1)), add_left_comm]
  refine add_le_add hb ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  exact hp.increment ha ((ht (mem_range.mp hi)).trans hm) x

theorem Chain.dyadic (hp : Chain N P) (hx : VariationLE N x B)
    (d : ℕ) (t : ℕ → ℕ) (hz : t 0 = 0) (ht : Monotone t) (hN : t (2^d) ≤ N) :
    energy ((fun i => P i (x i)) ∘ t) (2^d) ≤ ((d : ℝ)+2)^2 * B := by
  rw [show (d : ℝ)+2 = ((d : ℝ)+1)+1 by ring]
  refine combine (by positivity) (hp.dyadic_jumps hx d t hz ht hN) ?_
  exact (hp.project_energy (a := (d:ℝ)+1) (by positivity) ht hN x).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hx _ t hz ht hN) (by positivity)) _)

end DependentRotations
