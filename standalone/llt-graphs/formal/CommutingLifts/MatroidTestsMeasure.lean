module
public import CommutingLifts.MatroidTestsBand

/-!
# Schur multiplicity of a coordinate subspace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Equiv Cube Cube.Vertex Cube.Box Collisions Collisions.Staircase

namespace Band

variable {n m : ℕ} {K V : Type*} [Field K] {X : Box K n}

variable [Fintype V] [CharZero K] {a : Fin m → ℕ}

theorem vanish {D : Type*} [AddCommGroup D] [Module K D] [Module.Finite K D]
    [Subsingleton D] (ρ : Perm V →* Module.End K D) (ha : Antitone a) :
    Types.score ρ a = 0 := by
  have e : (0 : D →ₗ[K] D) ∈ Virtual.hom ρ ρ := fun _ _ => Subsingleton.elim _ _
  have h := Types.score_exact e e (fun _ _ _ => Subsingleton.elim _ _)
    (fun x => iff_of_true (Subsingleton.elim _ _) ⟨x, Subsingleton.elim _ _⟩)
    (fun x => ⟨x,Subsingleton.elim _ _⟩) ha
  exact h.trans (sub_self _)

theorem sum (A : Action V X) (S : Finset (Vertex n)) (ha : Antitone a) :
    Types.score (rep A S) a = ∑ u ∈ S, Types.score (A.atV u) a := by
  induction S using Finset.induction_on with
  | empty =>
    have := finite A ∅
    have : Subsingleton (space X ∅) := by
      constructor
      intro x y
      exact Subtype.ext (funext fun u =>
        (x.prop u (notMem_empty _)).trans (y.prop u (notMem_empty _)).symm)
    rw [sum_empty]
    exact vanish _ ha
  | @insert u S hu ih =>
    have := finite A S
    have := finite A (insert u S)
    have := A.finite u
    have i : embed X S u ∈ Virtual.hom (rep A S) (rep A (insert u S)) := fun _ _ => rfl
    have p : evaluate X S u ∈ Virtual.hom (rep A (insert u S)) (A.atV u) := fun _ _ => rfl
    have eq := Types.score_exact i p (fun _ _ h => Subtype.ext (congrArg (fun v : space X (insert u S) => v.val) h))
      (short X S u hu) (onto X S u) ha
    rw [sum_insert hu,← ih]
    omega

end Band

end MatroidTests

end
end CommutingLifts
