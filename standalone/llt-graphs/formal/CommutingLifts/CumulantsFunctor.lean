module
public import CommutingLifts.CumulantsTransition

/-!
# Naturality for additive maps on the actual relative cochains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System

open Chains Coordinate Matrix Degree
open scoped Classical

variable {s : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [CommRing K] [IsDomain K] (F : System K s I) (G : System K s J)

theorem map_delta {P M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M →+ N) (f : List P → M) (l : List P) :
    delta (fun t => B (f t)) l = B (delta f l) := by
  induction l generalizing f with
  | nil => rw [delta,delta,map_zero]
  | cons a l ih =>
    rw [delta,delta,map_sub,ih (fun t => f (a :: t))]

/-- Apply a family of additive maps in the free coordinates of each
first partition. They need not be linear over the polynomial ring. -/
def applyAt (B : Part s → (I → Pol K s) →+ (J → Pol K s))
    {n : ℕ} (v : F.diagram.Vec n) : G.diagram.Vec n :=
  fun e => B (e.1.val.headD ⊤) (fun i => v ⟨e.1,i⟩) e.2

def Compatible (B : Part s → (I → Pol K s) →+ (J → Pol K s)) :=
  ∀ π x, G.T π ⊥ bot_le *ᵥ B π x = B ⊥ (F.T π ⊥ bot_le *ᵥ x)

theorem read_map {B : Part s → (I → Pol K s) →+ (J → Pol K s)}
    (hB : F.Compatible G B) {n : ℕ} (v : F.diagram.Vec n) (l : List (Part s)) :
    G.diagram.read (F.applyAt G B v) l = B ⊥ (F.diagram.read v l) := by
  by_cases h : Good n l
  · rw [G.diagram.read_good _ _ h,F.diagram.read_good _ _ h]
    exact hB (l.headD ⊤) (fun i => v ⟨⟨l,h⟩,i⟩)
  · rw [Chains.Diagram.read, Chains.Diagram.read,dite_eq_right h,dite_eq_right h,map_zero]

theorem chain_map {B : Part s → (I → Pol K s) →+ (J → Pol K s)}
    (hB : F.Compatible G B) {n : ℕ} (v : F.diagram.Vec n) :
    G.diagram.boundary n (F.applyAt G B v) =
      F.applyAt G B (F.diagram.boundary n v) := by
  apply G.diagram.ext
  intro l hl
  rw [G.diagram.boundary_good _ _ hl,F.read_map G hB,F.diagram.boundary_good _ _ hl,
    ← map_delta]
  exact delta_eq _ _ fun t _ => F.read_map G hB v t

variable (w : Part s → I → ℕ) (d : ℕ)

def part (π : Part s) : (I → Pol K s) →+ (I → Pol K s) where
  toFun x i := slice (w π i) d (x i)
  map_zero' := by ext1; simp
  map_add' := by intro x y; ext1; simp

omit [IsDomain K] in
theorem truncation (h : F.Graded w) : F.Compatible F (part w d) := by
  intro π x
  funext i
  exact (Degree.preserve (h π ⊥ bot_le) d x i).symm

end Restrictions.System

end Cumulants

end
end CommutingLifts
