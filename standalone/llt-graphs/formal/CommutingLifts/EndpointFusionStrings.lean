module
public import CommutingLifts.OrthogonalJetsConnecting
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Even commuting maps between odd Jordan strings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Strings

/-- A homogeneous Jordan string starting in parity sign s has signs
s, -s, s, ... .  No assumption on s is needed for the trace identity. -/
def alt (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

def parity (i : ℕ) : ℤ := if i % 2 = 0 then 0 else 1

theorem alternating (a b : ℕ) :
    ∑ i ∈ range a, alt (b+i) = alt b * parity a := by
  induction a with
  | zero => simp [parity]
  | succ a ih =>
    rw [sum_range_succ, ih]
    unfold alt parity
    split_ifs <;> omega

/-- The allowable images of a cyclic generator are the last
min(a,b) positions in the target string. -/
def trace (a b : ℕ) : ℤ :=
  ∑ i ∈ range (min a b), alt (b - a + i)

theorem reverse (a b : ℕ) :
    trace a b + trace b a = 2 * parity a * parity b := by
  unfold trace
  rw [alternating, alternating]
  unfold alt parity
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_right h]
    split_ifs <;> omega
  · rw [min_eq_right h, min_eq_left h]
    split_ifs <;> omega

theorem mixed (a b : ℕ) (s t : ℤ) :
    s*t*trace a b + t*s*trace b a =
        2*((s*parity a)*(t*parity b)) := by
  rw [mul_comm t s, ← mul_add, reverse]
  ring

variable {ι : Type*}

/-- The supertrace on the full commuting algebra is the square of
the signed dimension of the graded space of the strings. -/
theorem centralizer (I : Finset ι) (length : ι → ℕ) (sign : ι → ℤ) :
    ∑ i ∈ I, ∑ j ∈ I, sign i * sign j * trace (length i) (length j) =
       (∑ i ∈ I, sign i * parity (length i)) ^ 2 := by
  have hp := sum_congr (s₁ := I) (s₂ := I) rfl fun i _ =>
    sum_congr (s₁ := I) (s₂ := I) rfl fun j _ =>
      mixed (length i) (length j) (sign i) (sign j)
  simp only [sum_add_distrib, ← mul_sum] at hp
  rw [sum_comm (s := I) (t := I)
    (f := fun i j ↦ sign j * sign i * trace (length j) (length i))] at hp
  rw [sq, sum_mul]
  exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) (by rw [two_mul, hp])

end Strings

end EndpointFusion

end
end CommutingLifts
