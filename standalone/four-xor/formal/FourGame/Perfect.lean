module

public import FourGame.Measurement
public import FourGame.State

@[expose] public section

/-!
# A perfect quantum strategy for a four-question table

The observables depend only on the question seen by the corresponding
player. A single unit vector works simultaneously for all input pairs,
so no hypothesis about their distribution is needed.
-/

noncomputable section

namespace FourGame

open Finset

variable {G : Type*} [AddCommGroup G]
    (X : Type*) [Fintype X] [DecidableEq X]
    (L : Fin 4 → (G × G) →+ G) (s : G × G → ℂ)

/-- Here X is the local basis including the control bit.
Each probability is computed using the four local spectral projections. -/
def PerfectFor : Prop :=
  (∀ x, s x = 1 ∨ s x = -1) ∧
  ∃ (A : Fin 4 → G → Operator X) (ψ : Space (Fin 4 → X)),
    ‖ψ‖ = 1 ∧
    (∀ i d, (A i d).IsSymmetric ∧ Function.Involutive (A i d)) ∧
    ∀ x, let U := fun i => A i (L i x)
         jointOp U ψ = s x • ψ ∧
         (∀ o, 0 ≤ probability U ψ o) ∧
         (∑ o, probability U ψ o) = 1 ∧
         (∀ o, (∏ i, sign (o i)) ≠ s x → probability U ψ o = 0) ∧
         (∑ o : Fin 4 → Bool with (∏ i, sign (o i)) = s x, probability U ψ o) = 1

theorem perfect_of_eigen (hs : ∀ x, s x = 1 ∨ s x = -1)
    (A : Fin 4 → G → Operator X) (ψ : Space (Fin 4 → X))
    (hu : ‖ψ‖ = 1) (ha : ∀ i d, (A i d).IsSymmetric ∧ Function.Involutive (A i d))
    (he : ∀ x, jointOp (fun i => A i (L i x)) ψ = s x • ψ) :
    PerfectFor X L s := by
  refine ⟨hs,A,ψ,hu,ha,fun x => ?_⟩
  let U := fun i => A i (L i x)
  have hsymm (i) : (U i).IsSymmetric := (ha i _).1
  have hinv (i) : Function.Involutive (U i) := (ha i _).2
  exact ⟨he x, probability_nonneg U ψ, probability_sum U hsymm hinv hu,
    fun _ ho => wrong_zero U hinv (he x) ho, success U hsymm hinv hu (he x)⟩

namespace Table

variable [Fintype G] [DecidableEq G] {T : Table G}

namespace Phases

variable (P : T.Phases)

def observable (i : Fin 4) (d : G) : Operator (Bool × G) := (P.site i d).op

theorem tensor_eigen (x : G × G) :
    jointOp (fun i => P.observable i (T.read i x)) P.state = cis (P.target x) • P.state := by
  unfold observable
  rw [jointOp_monomial]
  exact P.op_state x

theorem perfect : PerfectFor (Bool × G) T.read (fun x => cis (P.target x)) :=
  perfect_of_eigen _ _ _ P.target_binary P.observable P.state P.state_unit
    (fun i d => ⟨P.site_symmetric i d, P.site_involutive i d⟩) P.tensor_eigen

end Phases

theorem exists_perfect (h : T.Compatible) :
    ∃ P : T.Phases, PerfectFor (Bool × G) T.read (fun x => cis (P.target x)) := by
  obtain ⟨P⟩ := T.has_phases h
  exact ⟨P,P.perfect⟩

end Table

end FourGame
