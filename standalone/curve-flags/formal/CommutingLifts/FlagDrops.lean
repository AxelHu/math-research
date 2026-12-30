module
public import CommutingLifts.FlagProfiles
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A parity estimate for jumps of an arbitrary length profile
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-- Twice the number of pairs, cast before the subtraction. -/
theorem two_pairs (a : ℕ) : 2 * (a.choose 2 : ℤ) = (a : ℤ) * (a - 1 : ℤ) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right]
    push_cast
    linarith

theorem six_triples (a : ℕ) :
    6 * (a.choose 3 : ℤ) = (a : ℤ) * (a - 1 : ℤ) * (a - 2 : ℤ) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 2]
    push_cast
    linarith [two_pairs a]

theorem two_triangle (a : ℕ) : 2 * (triangle a : ℤ) = (a : ℤ) * (a + 1 : ℤ) := by
  rw [triangle_eq, two_pairs]
  push_cast
  ring

/-- Total of the odd-numbered drops, starting with drop number zero. -/
def oddDrops : List ℕ → ℤ
  | [] => 0
  | b :: t => b - oddDrops t

/-- The exact price of balancing the two parities is bounded by a quadratic.
The inductive slack is (a-b) times (the remaining mass minus its odd drops). -/
theorem parity_bound {a v : ℕ} {t : List ℕ} (ht : Tail a v t) :
    0 ≤ oddDrops t ∧ oddDrops t ≤ a ∧ oddDrops t ≤ v ∧
    2 * correction a t ≤ (a - 1 : ℤ) * (v - a : ℤ) + oddDrops t * (a - oddDrops t) := by
  induction t generalizing a v with
  | nil =>
    rw [Tail] at ht
    subst v
    simp only [oddDrops, correction]
    refine ⟨by omega, by omega, by omega, ?_⟩
    push_cast
    linarith [two_pairs a]
  | cons b t ih =>
    rw [Tail] at ht
    obtain ⟨_, hba, hbv, hnext⟩ := ht
    obtain ⟨ho, hu, hv, hi⟩ := ih hnext
    rw [Nat.cast_sub hbv] at hv hi
    rw [oddDrops, correction]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hex := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hba)) (sub_nonneg.mpr hv)
    have hp := two_pairs (a-b)
    rw [Nat.cast_sub hba] at hp
    linarith only [hex, hp, hi, two_pairs b]

/-- Twenty-four times the cubic upper estimate, indexed by d, the order of the ideal. -/
def envelope (n d : ℕ) : ℤ :=
  12 * (n : ℤ) * (d+1 : ℤ) - (d : ℤ) * (d+2 : ℤ) * (2*(d : ℤ)+5)

theorem envelope_identity {n d v : ℕ} (h : n = triangle d + v) (p : ℤ) :
    envelope n d - 3*((d : ℤ)-2*p)^2 =
       24 * ((n : ℤ) - d + ((d+1).choose 3 : ℤ)) +
       12 * ((d - 1 : ℤ) * (v - d : ℤ) + p * (d - p)) := by
  have a := two_triangle d
  have b := six_triples (d+1)
  have e := congrArg (fun x : ℕ => (x : ℤ)) h
  dsimp only [envelope]
  push_cast at b e
  linear_combination 6 * ((d : ℤ) - 1) * a - 4 * b + (12 * (d : ℤ) - 12) * e

theorem profile_bound {n : ℕ} {p : ℕ × List ℕ} (hp : Profile n p) :
    24 * score n p ≤ envelope n p.1 := by
  obtain ⟨hd, hs, ht⟩ := hp
  have he := envelope_identity (Nat.add_sub_of_le hs).symm (oddDrops p.2)
  have hi := (parity_bound ht).2.2.2
  rw [score]
  linarith only [he, hi, sq_nonneg ((p.1 : ℤ) - 2 * oddDrops p.2)]

end Flags

end
end CommutingLifts
