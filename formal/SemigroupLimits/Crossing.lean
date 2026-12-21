import SemigroupLimits.Draws
import Mathlib.Tactic.Ring

/-!
# Symmetric increments and the strict threshold B/q

No regularity or equidistribution of the weights is assumed. A pair of
extra draws can cancel the previous displacement, but reversing all
extra pairs preserves a crossing in at least one direction.
-/

namespace SemigroupLimits

noncomputable section
open Finset

def outside (B t : ℝ) : ℝ := if B < |t| then 1 else 0
def high (B t : ℝ) : ℝ := if B < t then 1 else 0

theorem opposite_crossings (B t u v : ℝ) :
    outside B t ≤ outside B (t+u-v) + outside B (t+v-u) := by
  unfold outside
  have hh : |t+t| ≤ |t+u-v| + |t+v-u| := by
    convert abs_add_le (t+u-v) (t+v-u) using 2
    ring
  rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  split_ifs <;> linarith

namespace RowLaw

variable {A : Type*} [Fintype A] (p : RowLaw A) (k : A → ℝ)

def crossing (a b : ℕ) (B : ℝ) : ℝ :=
  p.draws k a (fun x => p.draws k b (fun y => outside B (x-y)))

def tail (M : ℝ) : ℝ := ∑ i, p.w i * high M (k i)

theorem symmetrize (n : ℕ) (B t : ℝ) :
    outside B t ≤ 2 * p.draws k n
      (fun x => p.draws k n (fun y => outside B (t+x-y))) := by
  let F (x y : ℝ) := outside B (t+x-y)
  have h : outside B t ≤ p.draws k n (fun x =>
      p.draws k n (fun y => F x y + F y x)) := by
    calc
      _ = p.draws k n (fun _ => p.draws k n (fun _ => outside B t)) := by
        rw [draws_const, draws_const]
      _ ≤ _ := p.draws_mono k n fun x => p.draws_mono k n fun y => opposite_crossings _ _ x y
  have he := p.draws_comm k n n F
  simp only [draws_add] at h
  rw [← he, ← two_mul] at h
  exact h

theorem crossing_append (a b n : ℕ) (B : ℝ) :
    p.crossing k (a+n) (b+n) B = p.draws k a (fun x => p.draws k b (fun y =>
      p.draws k n (fun u => p.draws k n (fun v => outside B (x-y+u-v))))) := by
  simp only [crossing, draws_append]
  apply congrArg (p.draws k a)
  funext x
  let F (u y : ℝ) := p.draws k n (fun v => outside B (x+u-(y+v)))
  rw [show p.draws k n (fun u => p.draws k b (fun y =>
      p.draws k n (fun v => outside B (x+u-(y+v))))) = _ from p.draws_comm k n b F]
  dsimp [F]
  simp_rw [show ∀ y u v : ℝ, x+u-(y+v) = x-y+u-v from by intros; ring]

theorem crossing_smaller (a b n : ℕ) (B : ℝ) :
    p.crossing k a b B ≤ 2 * p.crossing k (a+n) (b+n) B := by
  rw [crossing_append, crossing, ← draws_mul]
  apply p.draws_mono
  intro x
  rw [← draws_mul]
  exact p.draws_mono k b fun y => p.symmetrize k n B (x-y)

theorem one_way_upper (n : ℕ) (M : ℝ) :
    p.draws k n (high (n*M)) ≤ n * p.tail k M := by
  induction n with
  | zero => simp [draws_zero, high]
  | succ n ih =>
    rw [draws_succ]
    calc
      _ ≤ ∑ i, p.w i * (high M (k i) + p.draws k n (high (n*M))) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (p.weight_nonneg i)
        rw [← p.draws_const k n (high M (k i)), ← draws_add]
        apply p.draws_mono
        intro x
        simp only [high, Nat.cast_succ]
        split_ifs <;> linarith
      _ = p.tail k M + p.draws k n (high (n*M)) := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, p.total, one_mul, tail]
      _ ≤ _ := by rw [Nat.cast_succ]; linarith

theorem crossing_upper (hk : ∀ i, 0 ≤ k i) (a b : ℕ) (M : ℝ) :
    p.crossing k a b ((a+b : ℕ)*M) ≤ (a+b : ℕ) * p.tail k M := by
  have hpt : ∀ x y, 0 ≤ x → 0 ≤ y →
      outside ((a+b : ℕ)*M) (x-y) ≤ high (a*M) x + high (b*M) y := by
    intro x y hx hy
    have ht : |x - y| ≤ x + y := abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [outside, high, Nat.cast_add]
    split_ifs <;> linarith
  calc
    _ ≤ p.draws k a (fun x => p.draws k b (fun y => high (a*M) x + high (b*M) y)) := by
      simp only [crossing, draws_sum]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.weight_nonneg _)
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.weight_nonneg _)
      exact hpt _ _ (sum_nonneg fun _ _ => hk _) (sum_nonneg fun _ _ => hk _)
    _ ≤ _ := by
      simp only [draws_add, draws_const, Nat.cast_add, add_mul]
      exact add_le_add (p.one_way_upper k a M) (p.one_way_upper k b M)

theorem lower_draws (n : ℕ) (M : ℝ) {B t : ℝ}
    (h : B ≤ t + n*M) (h0 : n = 0 → B < t) :
    p.tail k M ^ n ≤ p.draws k n (fun x => outside B (t+x)) := by
  induction n generalizing t with
  | zero =>
    have h' := (h0 rfl).trans_le (le_abs_self t)
    simp [draws_zero, outside, h']
  | succ n ih =>
    rw [pow_succ', draws_succ, tail, sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (p.weight_nonneg i)
    by_cases hi : M < k i
    · have hs : B < t + k i + n*M := by rw [Nat.cast_succ] at h; linarith
      rw [high, if_pos hi, one_mul]
      simp_rw [← add_assoc]
      exact ih hs.le (by intro h'; simpa [h'] using hs)
    · rw [high, if_neg hi, zero_mul]
      calc
        0 = p.draws k n (fun _ => 0) := (p.draws_const k n 0).symm
        _ ≤ _ := by
          apply p.draws_mono
          intro x
          unfold outside
          split <;> norm_num

theorem crossing_lower {n : ℕ} (hn : 0 < n) (M : ℝ) :
    p.tail k M ^ n ≤ p.crossing k n 0 (n*M) := by
  have h := p.lower_draws k n M (B := n*M) (t := 0) (by simp)
    (fun he => (hn.ne' he).elim)
  simpa [crossing, draws_zero] using h

end RowLaw
end
end SemigroupLimits
