module
public import CommutingLifts.FlagDrops
public import Mathlib.Data.Nat.Sqrt

/-!
# Choosing the order in the discrete cubic envelope
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-- Nearest integer to the peak in the order parameter, adjusted for rounding. -/
def center (n : ℕ) : ℕ := (2*n+1).sqrt - 1

def Band (n d : ℕ) : Prop :=
  (d + 1 : ℤ)^2 ≤ 2*(n : ℤ)+1 ∧ 2*(n : ℤ)+1 < (d + 2 : ℤ)^2

theorem center_band (n : ℕ) : Band n (center n) := by
  have hp : 1 ≤ (2*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
  have h : (center n : ℤ) + 1 = ((2*n+1).sqrt : ℤ) := by
    unfold center
    omega
  rw [Band, show (center n + 2 : ℤ) = center n + 1 + (1 : ℤ) by omega, h]
  constructor
  · exact_mod_cast Nat.sqrt_le' (2*n+1)
  · have ht : 2*n+1 < ((2*n+1).sqrt + 1)^2 := Nat.sqrt_lt'.mp (by omega)
    exact_mod_cast ht

theorem envelope_step (n d : ℕ) :
    envelope n (d+1) - envelope n d = 12*(n : ℤ) + 3 - 6*(d + 2 : ℤ)^2 := by
  unfold envelope
  push_cast
  ring

theorem rising {n a b : ℕ} (h : a ≤ b) (hb : (b + 1 : ℤ)^2 ≤ 2*(n : ℤ)) :
    envelope n a ≤ envelope n b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    push_cast at hb
    have ht : (k + 1 : ℤ)^2 ≤ 2*(n : ℤ) := by nlinarith
    linarith only [ih ht, envelope_step n k, hb]

theorem falling {n a b : ℕ} (h : a ≤ b) (ha : 2*(n : ℤ)+1 < (a + 2 : ℤ)^2) :
    envelope n b ≤ envelope n a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hle : (a + 2 : ℤ)^2 ≤ (k + 2 : ℤ)^2 := by
      have hh : (a : ℤ) ≤ k := by omega
      nlinarith
    linarith only [ih, envelope_step n k, ha, hle]

/-- Only the immediate predecessor can give a larger envelope, by at most 3. -/
theorem near_maximum {n d : ℕ} (h : Band n d) (j : ℕ) :
    envelope n j ≤ envelope n d + 3 := by
  obtain ⟨hlo, hhi⟩ := h
  rcases le_or_gt d j with hj|hj
  · linarith [falling hj hhi]
  · cases d with
    | zero => omega
    | succ k =>
      push_cast at hlo
      have ht : (k + 1 : ℤ)^2 ≤ 2*(n : ℤ) := by nlinarith
      linarith only [rising (show j ≤ k by omega) ht, envelope_step n k, hlo]

theorem band_tail {n d : ℕ} (h : Band n d) :
    triangle d ≤ n ∧ d ≤ 2*(n - triangle d) ∧ 2*(n - triangle d) ≤ 3*d+2 := by
  obtain ⟨hlo, hhi⟩ := h
  have h1 : (d : ℤ) ≤ 2*((n : ℤ)-triangle d) := by linarith [two_triangle d]
  have h2 : 2*((n : ℤ)-triangle d) < 3*(d : ℤ)+3 := by linarith [two_triangle d]
  omega

end Flags

end
end CommutingLifts
