import LabelledTrees.Iterates

/-!
# The finite offspring laws

The first process starts at one ancestor. The second process records
the number of additional representatives of the label on the spine.
Both expectations are explicit binomial sums at every generation.
-/

namespace LabelledTrees

open Finset
noncomputable section

/-- Expected value of f(X) for X binomial with m trials and parameter p. -/
def binomialMean (m : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), p ^ j * (1 - p) ^ (m - j) * (m.choose j) * f j

theorem binomial_one (m : ℕ) (p : ℝ) :
    binomialMean m p (fun _ ↦ 1) = 1 := by
  simp only [binomialMean, mul_one, ← add_pow, add_sub_cancel, one_pow]

theorem binomial_pgf (m : ℕ) (p u : ℝ) :
    binomialMean m p (fun j ↦ (1 + u)^j) = (1 + p * u)^m := by
  rw [show 1 + p * u = p * (1 + u) + (1 - p) by ring, add_pow]
  unfold binomialMean
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

theorem binomial_bias (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binomialMean (m + 1) p (fun j ↦ (j : ℝ) * f j) =
    ((m : ℝ) + 1) * p * binomialMean m p (fun j ↦ f (j + 1)) := by
  unfold binomialMean
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  have he := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.add_one_mul_choose_eq m j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at he
  rw [pow_succ, Nat.add_sub_add_right]
  calc
    _ = p ^ j * p * (1 - p) ^ (m - j) *
        (((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * f (j + 1) := by
          push_cast
          ring
    _ = _ := by rw [← he]; ring

/-- Ordinary population for a prescribed target word. -/
def ordinary (M : ℕ) (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 1
  | n + 1, f => ordinary M p n (fun z ↦ binomialMean (M * z) p f)

/-- Off-spine count. Given z other particles, the next count is
Bin(M z + M - 1,p). Add one when evaluating a test on total population. -/
def others (M : ℕ) (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => others M p n (fun z ↦ binomialMean (M * z + (M - 1)) p f)

theorem ordinary_one (M : ℕ) (p : ℝ) (n : ℕ) :
    ordinary M p n (fun _ ↦ 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [ordinary, binomial_one] using ih

theorem others_one (M : ℕ) (p : ℝ) (n : ℕ) :
    others M p n (fun _ ↦ 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [others, binomial_one] using ih

theorem ordinary_mul (M : ℕ) (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ordinary M p n (fun z ↦ c * f z) = c * ordinary M p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [ordinary, ordinary, ← ih]
    congr 1
    ext z
    unfold binomialMean
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

theorem others_mul (M : ℕ) (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    others M p n (fun z ↦ c * f z) = c * others M p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [others, others, ← ih]
    congr 1
    ext z
    unfold binomialMean
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

theorem bias_identity {M : ℕ} (hM : 2 ≤ M) (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ordinary M p n (fun j ↦ (j : ℝ) * f j) =
      ((M : ℝ) * p)^n * others M p n (fun j ↦ f (j + 1)) := by
  induction n generalizing f with
  | zero => simp [ordinary, others]
  | succ n ih =>
    let F := fun z ↦ (M : ℝ) * p * binomialMean (M * z - 1) p (fun j ↦ f (j + 1))
    have he : (fun z : ℕ ↦ binomialMean (M * z) p (fun j ↦ (j : ℝ) * f j)) =
        (fun z : ℕ ↦ (z : ℝ) * F z) := by
      ext z
      by_cases hz : z = 0
      · subst z
        simp [binomialMean]
      have ht : 0 < M * z := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz)
      have ha := binomial_bias (M * z - 1) p f
      rw [Nat.sub_add_cancel ht] at ha
      rw [ha]
      unfold F
      rw [Nat.cast_sub ht, Nat.cast_mul, Nat.cast_one]
      ring
    rw [ordinary, he, ih, others, pow_succ, mul_assoc, ← others_mul M p ((M : ℝ) * p)]
    congr 1
    apply congrArg (others M p n)
    ext z
    unfold F
    rw [Nat.mul_succ, Nat.add_sub_assoc (by omega)]

end

end LabelledTrees
