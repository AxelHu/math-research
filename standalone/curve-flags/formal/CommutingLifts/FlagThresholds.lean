module
public import CommutingLifts.FlagDimension
public import CommutingLifts.FlagTable

/-!
# All four thresholds of the dimension function
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

theorem table_closed (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 22) : closed n = value n := by
  obtain ⟨h₁, p, hp, ep⟩ := closed_optimum n lo
  obtain ⟨h₂, q, hq, eq⟩ := table n lo hi
  rw [← ep, ← eq]
  exact le_antisymm (eq ▸ h₂ p hp) (ep ▸ h₁ q hq)

/-- A lower bound from a fixed order, usable even outside its natural band. -/
theorem all_lower (n : ℕ) :
    2 * (n : ℤ) - 7 ≤ closed n ∧ 3 * (n : ℤ) - 22 ≤ closed n := by
  have h₁ := near_maximum (center_band n) 3
  have h₂ := near_maximum (center_band n) 5
  have e₁ : envelope n 3 = 48*(n : ℤ)-165 := by unfold envelope; push_cast; ring
  have e₂ : envelope n 5 = 72*(n : ℤ)-525 := by unfold envelope; push_cast; ring
  unfold closed
  omega

/-- The fiber over a single moving point on a line first exceeds n at six. -/
theorem line_threshold {n : ℕ} (hn : 1 ≤ n) :
    closed n + 1 ≤ n ↔ n ≤ 5 := by
  by_cases hs : n ≤ 6
  · rw [table_closed n hn (by omega)]
    interval_cases n <;> decide +kernel
  · have := (all_lower n).1
    omega

/-- The locus over one planar cluster first reaches codimension one at nineteen. -/
theorem divisor_threshold {n : ℕ} (hn : 3 ≤ n) :
    closed n + 2 ≤ 2*(n : ℤ)-2 ↔ n ≤ 18 := by
  by_cases hs : n ≤ 18
  · rw [table_closed n (by omega) (by omega)]
    interval_cases n <;> decide +kernel
  · have := (all_lower n).2
    omega

theorem component_threshold {n : ℕ} (hn : 2 ≤ n) :
    closed n + 2 < 2*(n : ℤ) ↔ n ≤ 19 := by
  by_cases hs : n ≤ 19
  · rw [table_closed n (by omega) (by omega)]
    interval_cases n <;> decide +kernel
  · have := (all_lower n).2
    omega

theorem excess_threshold {n : ℕ} (hn : 1 ≤ n) :
    closed n + 2 ≤ 2*(n : ℤ) ↔ n ≤ 20 := by
  by_cases hs : n ≤ 20
  · rw [table_closed n hn (by omega)]
    interval_cases n <;> decide +kernel
  · have := (all_lower n).2
    omega

end Flags

end
end CommutingLifts
