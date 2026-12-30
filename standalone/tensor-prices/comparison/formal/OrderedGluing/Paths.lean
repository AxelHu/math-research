module

public import OrderedGluing.Trace
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# A uniform bound using ballot paths

Path codes depend only on the stack height and the number of letters
left to read. In particular the budget for eight signed positions is
fourteen, independently of the player and challenge sets.
-/

namespace OrderedPhases.Power.Stack

def paths (d : ℕ) : ℕ → Finset ℕ
  | 0 => if d = 0 then {0} else ∅
  | n + 1 => (paths (d+1) n).image (2^n + ·) ∪
      (if d = 0 then ∅ else paths (d-1) n)

def ballot (d : ℕ) : ℕ → ℕ
  | 0 => if d = 0 then 1 else 0
  | n + 1 => ballot (d+1) n + (if d = 0 then 0 else ballot (d-1) n)

theorem paths_card_le (d n : ℕ) : (paths d n).card ≤ ballot d n := by
  induction n generalizing d with
  | zero => by_cases h : d = 0 <;> simp [ballot, paths, h]
  | succ n ih =>
    rw [ballot, paths]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (ih _)) ?_)
    split
    · simp
    exact ih _

theorem ballot_le (d n : ℕ) : ballot d n ≤ 2^n := by
  induction n generalizing d with
  | zero => by_cases h : d = 0 <;> simp [h, ballot]
  | succ n ih =>
    rw [ballot, pow_succ, Nat.mul_two]
    refine Nat.add_le_add (ih _) ?_
    split
    · exact Nat.zero_le _
    exact ih _

theorem eight_letters : ballot 0 8 = 14 := by rfl

variable {X D : Type*} [DecidableEq D] (u : X → D)

theorem code_mem {s w : Tape X} (h : Valid u s w) :
    code u s w ∈ paths s.length w.length := by
  induction w generalizing s with
  | nil => simp [h.finish u, code, paths]
  | cons x w ih =>
    have hn := ih (h.step u)
    rw [code, List.length_cons, paths, Finset.mem_union]
    cases hb : bit u s x with
    | true =>
      left
      rw [ite_eq_left rfl]
      refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
      rw [(push u s x hb).1, List.length_cons] at hn
      rwa [(push u s x hb).1]
    | false =>
      right
      obtain ⟨a, t, rfl, _, ha, _⟩ := pop u s x hb
      rw [ha] at hn ⊢
      simpa using hn

end OrderedPhases.Power.Stack
