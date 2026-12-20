import RealMultipliers.Slow
import RealMultipliers.Exchange

/-! A single adjacent transposition isolates the lower endpoint. The
matching includes all ordinary and cyclic counts, with arbitrary tails. -/

noncomputable section
namespace RealMultipliers.Example.Slow
open Letter Blocks

def pair (k : ℕ) (s : Bool) : List Letter :=
  [F] ++ List.replicate k R ++ (if s then [R,G] else [G,R]) ++ List.replicate k R

theorem pair_length (k : ℕ) (s : Bool) : (pair k s).length = 2*k+3 := by
  cases s <;> simp [pair] <;> omega

theorem pair_swaps (k : ℕ) : Swaps 1 (pair k true) (pair k false) := by
  simpa [pair] using Swaps.step ([F] ++ List.replicate k R) R G (List.replicate k R)

theorem pair_matched (k : ℕ) : Matched k (pair k true) (pair k false) := by
  let D := List.replicate k R
  have he : [R] ++ D = D ++ [R] := by
    unfold D
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.cons_append]; exact congrArg (R :: ·) ih
  have hd : k ≤ D.length := by simp [D]
  have h := commute_with_tail [R] (D ++ [G]) D hd
    (by rw [he, List.take_append_of_le_length hd])
    (by rw [List.append_assoc, List.take_append_of_le_length hd])
  rw [← List.append_assoc [R], he] at h
  simpa [pair, D] using h.context [F] []

theorem pair_expand (k : ℕ) (s : Bool) :
    expand (pair k s) =
      [R] ++ ([F] ++ (List.replicate k R ++
        ((if false = s then [G,R] else [R,G]) ++ List.replicate k R))) := by
  unfold pair
  simp only [expand_append, expand_guard]
  cases s <;> simp [expand, code]

end RealMultipliers.Example.Slow
