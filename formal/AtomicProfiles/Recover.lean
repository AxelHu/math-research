import AtomicProfiles.Rates

/-! Summing prediction errors at the rates used in the concentration proof. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {d u : ℕ → ℝ} {m A : ℕ}

lemma rate_step (hm : 0 < m) (hA : 0 < A)
    (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 ≤ u j)
    (hs : ∀ j, d (j+1) ≤ 2 * u j + d j / 4) (j : ℕ) :
    rate (A*m) (j+1) * d (j+1) ≤
      4 * rate m j * u j + rate (A*m) j * d j / 2 := by
  have ht := mul_le_mul_of_nonneg_right (rate_succ (A*m) j) (hd (j+1))
  have hr := mul_le_mul_of_nonneg_left (hs j) (rate_nonneg (A*m) j)
  have hr' := rate_antitone hm (Nat.le_mul_of_pos_left m hA) j
  linarith only [ht,hr,mul_le_mul_of_nonneg_right hr' (hu j)]

theorem recovery_cost (hm : 0 < m) (hA : 0 < A)
    (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 ≤ u j) (hi : d 0 = m)
    (hs : ∀ j, d (j+1) ≤ 2 * u j + d j / 4) (J : ℕ) :
    (∑ j ∈ range J, rate (A*m) j * d j) + 2 * rate (A*m) J * d J ≤
       2 / A + 8 * ∑ j ∈ range J, rate m j * u j := by
  induction J with
  | zero =>
    rw [sum_range_zero, sum_range_zero, hi]
    rw [show (2:ℝ) / A = 2 * (1 / A) by ring]
    linarith only [rate_start hm hA]
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith only [ih,rate_step hm hA hd hu hs J]

theorem expected_load {q : ℕ → ℝ} {B δ : ℝ} (hB : 0 ≤ B)
    (hm : 0 < m) (hA : 0 < A)
    (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 ≤ u j) (hi : d 0 = m)
    (hs : ∀ j, d (j+1) ≤ 2 * u j + d j / 4)
    (hq : ∀ j, q j ≤ B * d j) {J : ℕ}
    (hδ : ∑ j ∈ range J, rate m j * u j ≤ δ) :
    ∑ j ∈ range J, rate (A*m) j * q j ≤ B * (2 / A + 8 * δ) := by
  have hh (j) : rate (A*m) j * q j ≤ B * (rate (A*m) j * d j) := by
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hq j) (rate_nonneg _ _)
  have h := sum_le_sum (s := range J) (fun j _ => hh j)
  rw [← mul_sum] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hB
  have ht := mul_nonneg (rate_nonneg (A*m) J) (hd J)
  linarith only [hδ,ht,recovery_cost hm hA hd hu hi hs J]

end AtomicProfiles
