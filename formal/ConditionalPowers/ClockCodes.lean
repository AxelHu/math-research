import ConditionalPowers.ProductClockEquilibrium
import Mathlib.Tactic

/-! The finite reverse-clock codes enumerate each bounded word exactly
once. This justifies summing the genuinely disjoint cylinder masses over
the same codes as the reversed renewal recursion. -/
noncomputable section
namespace ConditionalPowers.ClockCodes
open ProductClockEquilibrium

theorem decode_injective {A : Type*} (n : ℕ) : Function.Injective (@decode A n) := by
  induction n with
  | zero =>
    intro a b _
    change PUnit at a b
    exact Subsingleton.elim a b
  | succ n ih =>
    intro a b e
    change PUnit⊕(A×ClockWords A n) at a b
    rcases a with a|⟨x,a⟩ <;> rcases b with b|⟨y,b⟩
    · rw [Subsingleton.elim a b]
    · change []=y::decode b at e
      contradiction
    · change x::decode a=[] at e
      contradiction
    · change x::decode a=y::decode b at e
      obtain ⟨rfl,eh⟩ := List.cons.inj e
      rw [ih eh]

theorem decode_length_le {A : Type*} (n : ℕ) (a : ClockWords A n) :
    (decode a).length≤n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change PUnit⊕(A×ClockWords A n) at a
    rcases a with a|⟨a,w⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih w)

theorem decode_surj_bounded {A : Type*} (n : ℕ) (w : List A) (hw : w.length≤n) :
    ∃ x : ClockWords A n,decode x=w := by
  induction n generalizing w with
  | zero =>
    have h : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    exact ⟨PUnit.unit,h.symm⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨Sum.inl PUnit.unit,rfl⟩
    | cons a w =>
      obtain ⟨u,hu⟩ := ih w (Nat.le_of_succ_le_succ hw)
      exact ⟨Sum.inr (a,u),congrArg (List.cons a) hu⟩

#print axioms decode_injective
#print axioms decode_surj_bounded
end ConditionalPowers.ClockCodes
