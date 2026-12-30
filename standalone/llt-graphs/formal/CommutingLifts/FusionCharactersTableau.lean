module
public import CommutingLifts.FusionCharactersStraight

/-!
# Interleaving ordinary Littlewood–Richardson tableaux in both directions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- Ordinary Littlewood--Richardson tableaux of skew shape ν/α and content
β encoded by horizontal strips and ballot inequalities. -/
@[ext] structure LR (n : ℕ) (α β ν : Row) where
  path : Path
  start : path 0 = α
  finish : ∀ i ≥ n, path i = ν
  steps : ∀ i < n, Step n (β i) (path i) (path (i+1))
  tests : ∀ i, i+1 < n → Ballot (path i) (path (i+1)) (path (i+2))

variable {n : ℕ} {α β ν : Row}

namespace Shape

variable (h : Shape n α)
include h

theorem complete {i : ℕ} (hi : n ≤ i) : straight α i = α := by
  ext j
  by_cases hj : j < i
  · exact ite_eq_left hj
  · simp only [straight, ite_eq_right hj, h.tail j (by omega)]

theorem straight_step (i : ℕ) (hi : i < n) :
    Step n (α i) (straight α i) (straight α (i+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have h₁ := h.pos j
    have h₂ := h.dec j
    unfold straight
    split_ifs <;> omega
  · intro j hj
    simp only [straight, h.tail j hj, ite_self]
  · intro j hj
    simp only [straight, h.tail j hj, ite_self]
  · rw [mass_straight, ite_eq_left hi]

theorem straight_test (i : ℕ) :
    Ballot (straight α i) (straight α (i+1)) (straight α (i+2)) := by
  intro j
  unfold excess
  rw [mass_straight, mass_straight]
  have a := h.dec i
  simp only [Nat.succ_lt_succ_iff]
  split_ifs <;> omega

end Shape

def Ordered.tableau (p : Ordered n n α β ν) (h : Shape n α) : LR n α β ν where
  path := p.B
  start := by rw [← p.join, straight_unique p n le_rfl, h.complete le_rfl]
  finish := p.finish
  steps := fun i hi => (p.steps i hi).2
  tests := fun i hi => (p.tests i hi).2

def LR.pair (p : LR n α β ν) (h : Shape n α) : Ordered n n α β ν where
  A := straight α
  B := p.path
  start := by ext j; simp [straight]
  join := (h.complete le_rfl).trans p.start.symm
  extra := fun i hi => (h.complete hi).trans (h.complete le_rfl).symm
  finish := p.finish
  steps := fun i hi => ⟨h.straight_step i hi, p.steps i hi⟩
  tests := fun i hi => ⟨h.straight_test i, p.tests i hi⟩

def classical (n : ℕ) (α β ν : Row) (h : Shape n α) :
    Ordered n n α β ν ≃ LR n α β ν where
  toFun p := p.tableau h
  invFun p := p.pair h
  left_inv p := by
    apply Ordered.ext
    · funext i
      change straight α i = p.A i
      rcases le_total i n with hi | hi
      · exact (straight_unique p i hi).symm
      · rw [p.extra i hi, straight_unique p n le_rfl, h.complete hi, h.complete le_rfl]
    · rfl
  right_inv _ := rfl

def interleavedLR (n : ℕ) (α β ν : Row) (h : Shape n α) :
    Mixed n n α β ν ≃ LR n α β ν :=
  (shuffle n n α β ν).trans (classical n α β ν h)

end FusionCharacters

end
end CommutingLifts
