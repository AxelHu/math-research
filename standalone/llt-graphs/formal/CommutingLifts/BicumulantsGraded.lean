module
public import CommutingLifts.BicumulantsWeight

/-!
# Cochain projection for a bidegree and the trivial rotation character
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Chains Coordinate Matrix Restrictions
namespace Cover

variable {s : ℕ} {I K : Type*} [Fintype I] [Field K] (F : Cover K s I)
variable {J : Type*} [Fintype J] (G : Cover K s J)

/-- Apply a family of additive maps in the free coordinates of each
first partition. They need not be linear over the polynomial ring. -/
def applyAt (B : Part s → (I → Pol K s) →+ (J → Pol K s))
    {n : ℕ} (v : F.diagram.Vec n) : G.diagram.Vec n :=
  fun e => B (e.1.val.headD ⊤) (fun i => v ⟨e.1,i⟩) e.2

def Compatible (B : Part s → (I → Pol K s) →+ (J → Pol K s)) :=
  ∀ π x, G.eval π *ᵥ B π x = B ⊥ (F.eval π *ᵥ x)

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
    ← Restrictions.System.map_delta]
  exact delta_eq _ _ fun t _ => F.read_map G hB v t

variable (A : Scale s) (w : Part s → I → Bi) (d : Bi)

def Graded : Prop :=
  ∀ π i j, A.Balanced (w ⊥ i) (w π j) (F.eval π i j)

def part (π : Part s) : (I → Pol K s) →+ (I → Pol K s) where
  toFun x i := A.clip (w π i) d (x i)
  map_zero' := by ext1; simp
  map_add' := by intro x y; ext1; simp

theorem truncation (h : F.Graded A w) : F.Compatible F (part A w d) := by
  intro π x
  funext i
  change (∑ j, F.eval π i j * A.clip (w π j) d (x j)) =
    A.clip (w ⊥ i) d (∑ j, F.eval π i j * x j)
  rw [map_sum]
  exact sum_congr rfl fun j _ => (A.move (h π i j) d (x j)).symm

end Cover

end Bicumulants

end
end CommutingLifts
