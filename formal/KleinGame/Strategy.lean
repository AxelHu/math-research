import KleinGame.Observable
import KleinGame.State

/-!
# A perfect finite-dimensional strategy

Each matrix acts on the four basis vectors of one site. The common
state satisfies all eight signed tensor equations simultaneously.
-/

noncomputable section
namespace KleinGame

theorem coefficient (x : Row) (u : Basis) :
    phase (power x u) * state u = target x * state (turn x u) := by
  by_cases h : marked u = true
  · obtain ⟨hm, he⟩ := reflected x u h
    rw [state, if_pos h, state, if_pos hm, ← mul_div_assoc,
      ← phase_add, he, phase_add, phase_sign, mul_div_assoc]
  simp [state, (invariant x u).not.mpr h, h]

theorem eigenvector (x : Row) :
    (rowMatrix observable x).mulVec state = target x • state := by
  funext v
  have h := (action x state (turn x v)).trans (coefficient x (turn x v))
  rwa [turn_twice] at h

theorem perfect : Perfect observable state :=
  ⟨fun a s => ⟨hermitian a s, involution a s⟩, normalized, eigenvector⟩

theorem separation : (∃ M ψ, Perfect M ψ) ∧ ¬ Equatorial :=
  ⟨⟨observable, state, perfect⟩, no_equatorial⟩

end KleinGame
