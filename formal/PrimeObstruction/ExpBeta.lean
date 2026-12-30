import PrimeObstruction.ExpMix
import Mathlib.Tactic.Positivity

/-! # A signed quasi-shuffle identity

After fixing k+1 preceding letters, the total logarithm weight of the
merges of lists of lengths m and n is a signed factorial ratio. -/

noncomputable section
namespace PrimeObstruction.Series.Exp

def fac (n : ℕ) : ℚ := n.factorial

lemma fac_pos (n : ℕ) : 0 < fac n := by
  exact Nat.cast_pos.mpr n.factorial_pos

@[simp] lemma fac_zero : fac 0 = 1 := by simp [fac]

lemma fac_succ (n : ℕ) : fac (n+1) = ((n : ℚ)+1) * fac n := by
  simp [fac, Nat.factorial_succ]

def beta (k m n : ℕ) : ℚ :=
  (-1 : ℚ)^(k+m+n) * fac (k+m) * fac (k+n) / (fac k * fac (k+m+n+1))

lemma beta_symm (k m n : ℕ) : beta k m n = beta k n m := by
  unfold beta
  rw [Nat.add_right_comm k m n]
  ring

lemma beta_zero (k m : ℕ) :
    beta k m 0 = (-1 : ℚ)^(k+m) / (k+m+1 : ℕ) := by
  unfold beta
  rw [Nat.add_zero, Nat.add_zero, fac_succ, Nat.cast_succ]
  have h := fac_pos k
  have h' := fac_pos (k+m)
  field_simp

lemma beta_step (k m n : ℕ) :
    beta k (m+1) (n+1) = beta (k+1) m (n+1) + beta (k+1) (m+1) n +
      beta (k+1) m n := by
  simp only [beta, Nat.succ_add, Nat.add_succ]
  rw [fac_succ (k+n+1), fac_succ (k+m+1), fac_succ k, fac_succ (k+m+n+1+1),
    pow_succ (-1 : ℚ) (k+m+n+1)]
  have hk := fac_pos k
  have hmn := fac_pos (k+m+n+1+1)
  push_cast
  field_simp
  ring

lemma beta_initial (m n : ℕ) :
    beta 0 m (n+1) + beta 0 (m+1) n + beta 0 m n = 0 := by
  simp only [beta, Nat.zero_add, Nat.succ_add, Nat.add_succ, fac_zero, one_mul]
  rw [fac_succ m, fac_succ n, fac_succ (m+n+1), pow_succ (-1 : ℚ) (m+n)]
  have hmn := fac_pos (m+n+1)
  push_cast
  field_simp
  ring

end PrimeObstruction.Series.Exp
