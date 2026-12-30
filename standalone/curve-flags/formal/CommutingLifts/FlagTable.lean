module
public import CommutingLifts.FlagProfiles
public import Mathlib.Tactic.IntervalCases

/-!
# The first two dimension thresholds and the two unique maximizing profiles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-- The first twenty-two maxima. The value outside the table is a sentinel. -/
def value (n : ℕ) : ℤ :=
  [0,0,1,2,3,4,6,7,9,11,13,15,17,19,22,24,27,29,32,35,38,41,44].getD n 0

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 3500 in
theorem table (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 22) : Optimum n (value n) := by
  apply (check_iff ..).mp
  interval_cases n <;> decide +kernel

theorem on_line {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 5) {p : ℕ × List ℕ}
    (hp : Profile n p) : score n p + 1 ≤ (n : ℤ) := by
  have h := (table n lo (by omega)).1 p hp
  have h' : value n + 1 ≤ (n : ℤ) := by interval_cases n <;> decide +kernel
  omega

theorem no_large_exceptional {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 18) {p : ℕ × List ℕ}
    (hp : Profile n p) : score n p + 2 ≤ 2*(n : ℤ) - 2 := by
  have h := (table n (by omega) (by omega)).1 p hp
  have h' : value n + 2 ≤ 2*(n : ℤ) - 2 := by interval_cases n <;> decide +kernel
  omega

theorem collision {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 19) {p : ℕ × List ℕ}
    (hp : Profile n p) : score n p + 2 < 2*(n : ℤ) := by
  have h := (table n (by omega) (by omega)).1 p hp
  have h' : value n + 2 < 2*(n : ℤ) := by interval_cases n <;> decide +kernel
  omega

def peaks (n : ℕ) (b : ℤ) : List (ℕ × List ℕ) :=
  (profiles n).filter fun p => decide (score n p = b)

theorem peak_iff (n : ℕ) (b : ℤ) (p : ℕ × List ℕ) :
    p ∈ peaks n b ↔ Profile n p ∧ score n p = b := by
  simp only [peaks, List.mem_filter, profiles_exact, decide_eq_true_eq]

theorem peak_six (p : ℕ × List ℕ) :
    Profile 6 p ∧ score 6 p = 6 ↔ p = (2, [2,1]) := by
  have h : peaks 6 6 = [(2, [2,1])] := by decide +kernel
  rw [← peak_iff, h, List.mem_singleton]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3500 in
theorem peak_nineteen (p : ℕ × List ℕ) :
    Profile 19 p ∧ score 19 p = 35 ↔ p = (5, [3,1]) := by
  have h : peaks 19 35 = [(5, [3,1])] := by decide +kernel
  rw [← peak_iff, h, List.mem_singleton]

end Flags

end
end CommutingLifts
