import DistinctPressure.ShiftSum

/-!
# Entropy differences under a finite random shift

The finite identity below works even when the shift is larger than
the observation horizon. It allows arbitrary atoms in the first cell.
-/

noncomputable section
namespace DistinctPressure.Profile
open Finset

/-- A dyadic entropy profile has increments in [0,1] in one dimension. -/
structure Grid (H : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ H 0
  mono : Monotone H
  step : ∀ n, H (n+1) ≤ H n + 1

variable {H : ℕ → ℝ}

lemma Grid.increment (h : Grid H) {a b : ℕ} (hba : a ≤ b) :
    H b ≤ H a + (b - a : ℕ) := by
  induction b, hba using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Nat.succ_sub hab, Nat.cast_succ]
    linarith only [ih, h.step b]

lemma Grid.initial (h : Grid H) (n : ℕ) : H n ≤ H 0 + n := by
  simpa using h.increment (Nat.zero_le n)

/-- Exact cancellation leaves only the last l entries and the value at zero. -/
theorem delayed_sum (H : ℕ → ℝ) (N l : ℕ) :
    ∑ v ∈ range N, (H v - H (v-l)) =
      ∑ i ∈ range l, (H (N+i-l) - H 0) := by
  have h := Scale.shift_sum (fun k => H (k-l)) l N
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le]

theorem delayed_error (h : Grid H) (N l : ℕ) :
    |∑ v ∈ range N, (H v - H (v-l)) - l * H N| ≤ l * ((l : ℝ) + H 0) := by
  have hx : (l : ℝ) * H N = ∑ _ ∈ range l, H N := by simp [nsmul_eq_mul]
  rw [delayed_sum, hx, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : ℕ) (hi : i ∈ range l) :
      |H (N + i - l) - H 0 - H N| ≤ (l : ℝ) + H 0 := by
    have hil := mem_range.mp hi
    have h1 : N + i - l ≤ N := by omega
    have h2 : N - (N + i - l) ≤ l := by omega
    have h3 : ((N - (N + i - l) : ℕ) : ℝ) ≤ l := Nat.cast_le.mpr h2
    rw [abs_le]
    constructor
    · linarith only [h.increment h1, h3]
    · linarith only [h.mono h1, h.nonneg, Nat.cast_nonneg (α := ℝ) l]
  simpa [nsmul_eq_mul, mul_add] using sum_le_sum hb

/-- The law of a rounded prefix loss for a fixed number of packets. -/
structure Loss where
  support : Finset ℕ
  p : ℕ → ℝ
  nonneg : ∀ l ∈ support, 0 ≤ p l
  total : ∑ l ∈ support, p l = 1

namespace Loss
variable (r : Loss)

def mean : ℝ := ∑ l ∈ r.support, r.p l * l

def gain (H : ℕ → ℝ) (v : ℕ) : ℝ :=
  H v - ∑ l ∈ r.support, r.p l * H (v-l)

def remainder (x : ℝ) : ℝ := ∑ l ∈ r.support, r.p l * (l * (l + x))

theorem sum_error (h : Grid H) (N : ℕ) :
    |∑ v ∈ range N, r.gain H v - r.mean * H N| ≤ r.remainder (H 0) := by
  have hs (v : ℕ) : r.gain H v =
      ∑ l ∈ r.support, r.p l * (H v - H (v-l)) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, r.total, one_mul, gain]
  simp_rw [hs, mean]
  rw [sum_comm, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [← mul_sum, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (r.nonneg l hl)]
  exact mul_le_mul_of_nonneg_left (delayed_error h N l) (r.nonneg l hl)

end Loss
end DistinctPressure.Profile
