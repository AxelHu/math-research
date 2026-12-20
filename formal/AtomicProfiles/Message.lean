import AtomicProfiles.Charge

/-! The deterministic multiscale bound for arbitrary doubling costs. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {Φ : ℝ → ℝ} {D : ℝ} {N q : ℕ → ℕ}

theorem large_message (h : Doubling Φ D) (hp : ∀ j, 0 < N j)
    (hN : ∀ j, N (j+1) = 2 * N j) (hq : ∀ j, q j ≤ N j)
    (J : ℕ) (hL : 8 ≤ ∑ j ∈ range J, bits (N j) (q j)) :
    Φ (∑ j ∈ range J, bits (N j) (q j)) ≤
      16 * D^3 * ∑ j ∈ range J, weight Φ (N j) * q j := by
  let a := (∑ j ∈ range J, bits (N j) (q j)) / 8
  have ha : 1 ≤ a := by unfold a; linarith only [hL]
  have hpos : 0 < a := zero_lt_one.trans_le ha
  have he : (∑ j ∈ range J, bits (N j) (q j)) = 8*a := by unfold a; ring
  have hbits (i) (hi : i ∈ range J) : bits (N i) (q i) ≤ 8*a := by
    rw [← he]
    exact single_le_sum (f := fun j => bits (N j) (q j))
      (fun j _ => (Nat.cast_nonneg (q j)).trans (bits_at_least (hq j))) hi
  have hs := sum_le_sum (s := range J) (fun i hi =>
    single_charge h ha (hp i) (hq i) (hbits i hi))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, he] at hs
  have hu := mul_le_mul_of_nonneg_left (sum_spare hpos hp hN J) (h.nonneg (8*a))
  rw [he]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hs,hu]

theorem message_bound (h : Doubling Φ D) (hp : ∀ j, 0 < N j)
    (hN : ∀ j, N (j+1) = 2 * N j) (hq : ∀ j, q j ≤ N j) (J : ℕ) :
    Φ (∑ j ∈ range J, bits (N j) (q j)) ≤ D^3 * Φ 1 +
      16 * D^3 * ∑ j ∈ range J, weight Φ (N j) * q j := by
  have hD := zero_le_one.trans h.ratio
  rcases le_total 8 (∑ j ∈ range J, bits (N j) (q j)) with hl|hl
  · exact (large_message h hp hN hq J hl).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hD 3) (h.nonneg 1)))
  have ht : Φ 8 ≤ D^3 * Φ 1 := by simpa using cost_eight h (le_refl 1)
  have hsum : 0 ≤ ∑ j ∈ range J, weight Φ (N j) * q j :=
    sum_nonneg (fun j _ => mul_nonneg (weight_nonneg h _) (Nat.cast_nonneg _))
  exact ((h.mono hl).trans ht).trans (le_add_of_nonneg_right (by positivity))

end AtomicProfiles
