import CoordinateLaws.Error

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

def tail (c : ι → ℕ) (k : ℕ) : Finset ι := univ.filter fun i => k ≤ c i

def amplitude (q : ℝ) (c : ι → ℕ) (k : ℕ) : ℝ :=
  ((tail c k).card : ℝ) * exp (q * log k)

def clipped (q : ℝ) (c : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i, exp (q * log ((min (c i) k : ℕ) : ℝ))

def threshold (c : ι → ℕ) (k : ℕ) (i : ι) : ℕ :=
  if k ≤ c i then k else 0

omit [Fintype ι] in
theorem threshold_le (c : ι → ℕ) (k : ℕ) (i : ι) :
    threshold c k i ≤ c i := by
  unfold threshold
  split
  · assumption
  · exact Nat.zero_le _

theorem mass_threshold (c : ι → ℕ) (k : ℕ) :
    mass (threshold c k) = ((tail c k).card : ℝ) * (k : ℝ) := by
  calc
    _ = ∑ _ ∈ (tail c k), (k : ℝ) := by
      rw [tail, sum_filter]
      simp [mass, threshold]
    _ = _ := by simp

theorem mean_threshold {c : ι → ℕ} {k : ℕ} (h : 0 < mass (threshold c k)) :
    meanLog (threshold c k) = log k := by
  have hh : ∀ i, 0 < threshold c k i →
      log k ≤ log (threshold c k i) ∧ log (threshold c k i) ≤ log k := by
    intro i hi
    by_cases he : k ≤ c i
    · simp [threshold, he]
    · simp [threshold, he] at hi
  exact le_antisymm (meanLog_between h hh).2 (meanLog_between h hh).1

theorem score_threshold (q : ℝ) {c : ι → ℕ} {k : ℕ}
    (hk : 0 < k) (ht : (tail c k).Nonempty) :
    score q c (threshold c k) = (log (amplitude q c k) - q * log (mass c)) / (1 + q) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have ht' : (0 : ℝ) < (tail c k).card := by exact_mod_cast card_pos.mpr ht
  have hm : 0 < mass (threshold c k) := by
    rw [mass_threshold]
    exact mul_pos ht' hp
  rw [score_eq, mean_threshold hm, mass_threshold, log_mul ht'.ne' hp.ne', amplitude,
    log_mul ht'.ne' (exp_pos _).ne', log_exp]
  congr 1
  ring

theorem clipped_step (q : ℝ) (c : ι → ℕ) (k : ℕ) :
    clipped q c (k + 1) - clipped q c k = ((tail c (k + 1)).card : ℝ) *
        (exp (q * log (↑(k + 1 : ℕ))) - exp (q * log k)) := by
  rw [clipped, clipped, ← sum_sub_distrib]
  conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
  rw [tail, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : k + 1 ≤ c i
  · rw [if_pos h, min_eq_right h, min_eq_right (Nat.le_of_succ_le h)]
  · have he : c i ≤ k := Nat.le_of_not_gt h
    rw [if_neg h, min_eq_left he, min_eq_left (Nat.le.step he), sub_self]

end CoordinateLaws
