module
public import CommutingLifts.MatroidTestsPairHits
public import CommutingLifts.MatroidTestsRookPlaced
public import CommutingLifts.MatroidTestsPlaced

/-!
# A common placement and the required inclusions for the whole rook cube
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Restrictions Stock Equiv MvPolynomial
namespace Rooks

variable {s n : ℕ} {V : Type} {K : Type*} [Fintype V] [Field K]
    (R : Rooks s V) (o : OrderCode s)

variable (S : Rooks s V) (ot : Function.Surjective R.tag) (os : Function.Surjective S.tag)
    (e : Bridge.Edge (Fin (s+1)))

theorem flag_le (ht : R.tag = S.tag) (h : ∀ i j, S.meets o e i j → R.meets o e i j)
    (r : ℕ) (K : Type*) [Field K] :
    (R.placement o ot K).level e r ≤ (S.placement o os K).level e r := by
  intro v hv
  change v ∈ (R.label o ot).filtration K e r at hv
  change v ∈ (S.label o os).filtration K e r
  rw [R.flag_iff o ot] at hv
  rw [S.flag_iff o os]
  obtain ⟨f,hf,he⟩ := hv
  refine ⟨f,?_,?_⟩
  · intro i j hij w
    have hp := hf i j (h i j hij) w
    have eq : @Equiv.swap V (R.skew o).order.toDecidableEq i j =
        @Equiv.swap V (S.skew o).order.toDecidableEq i j :=
      congrArg (fun d => @Equiv.swap V d i j) (Subsingleton.elim _ _)
    erw [eq] at hp
    exact hp
  · rw [← ht]
    exact he

end Rooks

namespace PairsAt
open Cube Cube.Vertex

variable {n s : ℕ} {I : Type} [Fintype I] {o : OrderCode s}
    (L : PairsAt o I) (f : Fin n → I)

def tuple (u : Vertex n) := (L.strip f u).label o (L.onto f u)

def placed (T : Groups s n) (ht : T.transversal (L.edge ∘ f)) :
    Placed (L.tuple f) (Rooks.regular (Pieces s I) ℚ) o.symm T where
  P u := (L.strip f u).placement o (L.onto f u) ℚ
  later {_ u v} h e j :=
    (L.strip f u).flag_le o (L.strip f v) (L.onto f u) (L.onto f v)
      e (show (L.strip f u).tag = (L.strip f v).tag from rfl) (L.less f e h) j ℚ
  fixed {i u v} h e hn j :=
    (L.strip f v).flag_le o (L.strip f u) (L.onto f v) (L.onto f u)
      e (show (L.strip f v).tag = (L.strip f u).tag from rfl)
      (L.same f e h (fun he => hn (show Rooks.key o e ∈ T.group i from he ▸
        (show L.edge (f i) ∈ T.group i from ht i)))) j ℚ

end PairsAt

end MatroidTests

end
end CommutingLifts
