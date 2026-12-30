module
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Finset.Basic

/-!
# Identifying separate weights of the first two row operators
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Tags
abbrev Edge (A : Type*) := A × ℕ
def after {A : Type*} (a : Edge A) : Edge A := (a.1, a.2+1)

variable {A : Type*} {p q a b : Edge A}
def pair (p q : Edge A) : Multiset (Edge A) := {p, q}
def long (p q : Edge A) : Multiset (Edge A) := {p, after p, q}

lemma unordered (h : pair p q = pair a b) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have m : p = a ∨ p = b := by
    have : p ∈ pair a b := by rw [← h]; simp [pair]
    simpa [pair] using this
  unfold pair at h
  rcases m with rfl|rfl
  · exact Or.inl ⟨rfl, by simpa using h⟩
  · rw [Multiset.pair_comm] at h
    exact Or.inr ⟨rfl, by simpa using h⟩

lemma pair_unique (h : pair p q = pair a b) (hp : p.1 = a.1)
    (hsep : a.1 ≠ b.1 ∨ b = a) : p = a ∧ q = b := by
  rcases unordered h with e|⟨rfl,rfl⟩
  · exact e
  · rcases hsep with e|e
    · exact False.elim (e hp.symm)
    · exact ⟨e, e.symm⟩

lemma long_unique (h : long p q = long a b) (hp : p.1 = a.1)
    (hsep : a.1 ≠ b.1 ∨ b = a ∨ b = after a) : p = a ∧ q = b := by
  have locate (z : Edge A) (hz : z ∈ long p q) (hh : z.1 = a.1) :
      z = a ∨ z = after a := by
    rw [h] at hz
    simp [long] at hz
    rcases hz with e|e|rfl
    · exact Or.inl e
    · exact Or.inr e
    · exact hsep.resolve_left (fun hne => hne hh.symm)
  have e := locate p (by simp [long]) hp
  have f := locate (after p) (by simp [long]) hp
  rcases e with rfl|e
  · exact ⟨rfl, by simpa [long] using h⟩
  · rw [e] at f
    have w : a.2 + 1 + 1 = a.2 ∨ a.2 + 1 + 1 = a.2 + 1 :=
      f.imp (congrArg Prod.snd) (congrArg Prod.snd)
    omega
end Tags

end JetNext

end
end CommutingLifts
