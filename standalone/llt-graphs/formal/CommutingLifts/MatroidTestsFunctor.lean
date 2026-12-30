module
public import CommutingLifts.MatroidTestsInjection

/-!
# Natural maps and homogeneous projections commute with flat comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix Degree

namespace Flats

variable {s d : ℕ} {K I J : Type*} [Field K] [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I) (B : System K s J)
    (F : Flats s d P) (G : Flats s d Q)

variable {n : ℕ}

def applyAt (b : Part s → (I → Pol K d) →+ (J → Pol K d))
    (v : (F.diagram S A).Vec n) : (F.diagram S B).Vec n :=
  fun e => b (F.label (e.1.val.headD ⊤)) (fun i => v ⟨e.1,i⟩) e.2

/-- Naturality to the common discrete ambient partition suffices. -/
def Compatible (b : Part s → (I → Pol K d) →+ (J → Pol K d)) : Prop :=
  ∀ π x, S.matrix B π ⊥ bot_le *ᵥ b π x = b ⊥ (S.matrix A π ⊥ bot_le *ᵥ x)

variable {b : Part s → (I → Pol K d) →+ (J → Pol K d)}

theorem read_apply (hb : Compatible S A B b) (v : (F.diagram S A).Vec n)
    (l : List P) :
    (F.diagram S B).read (F.applyAt S A B b v) l = b ⊥ ((F.diagram S A).read v l) := by
  by_cases h : Good n l
  · rw [(F.diagram S B).read_good _ _ h,(F.diagram S A).read_good _ _ h]
    exact hb (F.label (l.headD ⊤)) (fun i => v ⟨⟨l,h⟩,i⟩)
  · rw [Diagram.read, Diagram.read, dite_eq_right h, dite_eq_right h, map_zero]

theorem apply_boundary (hb : Compatible S A B b) (v : (F.diagram S A).Vec n) :
    (F.diagram S B).boundary n (F.applyAt S A B b v) =
      F.applyAt S A B b ((F.diagram S A).boundary n v) := by
  apply (F.diagram S B).ext
  intro l hl
  rw [(F.diagram S B).boundary_good _ _ hl,F.read_apply S A B hb,
    (F.diagram S A).boundary_good _ _ hl, ← System.map_delta]
  exact delta_eq _ _ fun t _ => F.read_apply S A B hb v t

theorem apply_pull (hb : Compatible S A B b) (v : (G.diagram S A).Vec n) :
    F.applyAt S A B b (F.pull S A G n v) =
      F.pull S B G n (G.applyAt S A B b v) := by
  apply (F.diagram S B).ext
  intro l hl
  rw [F.read_apply S A B hb, F.pull_good S A G _ _ hl,
    F.pull_good S B G _ _ hl, G.read_apply S A B hb]

def cut (d : ℕ) (K : Type*) [Field K] (w : Part s → I → ℕ) (j : ℕ)
    (π : Part s) : (I → Pol K d) →+ (I → Pol K d) where
  toFun x i := slice (w π i) j (x i)
  map_zero' := by ext1; simp
  map_add' := by intro x y; ext1; simp

theorem preserves (w : Part s → I → ℕ) (hw : A.Graded w) (j : ℕ) :
    Compatible S A A (cut d K w j) := by
  intro π x
  funext i
  exact (Degree.preserve (S.graded A hw π ⊥ bot_le) j x i).symm

end Flats

end MatroidTests

end
end CommutingLifts
