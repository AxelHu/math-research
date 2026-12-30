module
public import CommutingLifts.CollisionsForestChanges

/-!
# Forest differences from the shifted pair LLT exponents alone, and the rectangle specialization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Cumulants.Cube Cumulants.Cube.Vertex
open Equiv Matrix Module Finset
open scoped Classical
universe u

attribute [local instance high] Split.regionEq
namespace Forest
open Regular Labelled Motion.Arrow Staircase

variable {I U : Type u} [LinearOrder I] {n s t m : ℕ} {K : Type*} [Field K]
    {A : Vertex n → Labelled I} {c : I → Clr s} {E : Edges s n}


variable [Fintype I]
open Polynomial

/-- An arbitrary realized forest of increases in the pair powers.
Only the reference tuple needs the ungraded test. Orders of diagrams
may vary from vertex to vertex. No comparison maps are required as input. -/
theorem pair_powers (h : Changes A c E) (hi : Independent E) (m : ℕ) :
    Cumulative.Positive (Fintype.card (A (initial n)).V) 0
      (difference (fun u => ((A u).setting c).cumulant m)) ∧
    Cumulative.Positive (Fintype.card (A (initial n)).V) n
      (difference (fun u => (A u).base.llt (fun _ => True) m)) ∧
    ∃ q : Clr s → Clr n, Function.Surjective q ∧ Independent (moveAlong E q) ∧
      difference (fun u => (A u).base.llt (fun _ => True) m) =
        MvPolynomial.C ((X-1)^n : ℤ[X]) *
          difference (fun u => ((A u).setting (q ∘ c)).cumulant m) :=
  Board.mixed h.labels hi h.locality m

theorem rectangles (hi : Independent E)
    (hs : ∀ x, SameSingles (A (initial n)) (A x))
    (hr : Rect.Rectangular (A (initial n)).grid)
    (hp : ∀ {i x y}, Edge i x y → ∀ d, (A x).Order (A y) d)
    (hf : ∀ {i x y}, Edge i x y → ∀ d, ¬Across c (E i) d → (A y).Order (A x) d) (m : ℕ) :
    Cumulative.Positive (Fintype.card (A (initial n)).V) 0
      (difference (fun u => ((A u).setting c).cumulant m)) ∧
    Cumulative.Positive (Fintype.card (A (initial n)).V) n
      (difference (fun u => (A u).base.llt (fun _ => True) m)) := by
  have h := pair_powers (A := A) (c := c) ⟨hs,rectangular _ hr,hp,hf⟩ hi m
  exact ⟨h.1,h.2.1⟩

theorem kernel_coefficient (h : Changes A c E) (hi : Independent E)
    (a : Fin m → ℕ) (ha : Antitone a) (d : ℕ) :
    (Alternant.schurCoeff a (difference (fun u => ((A u).setting c).cumulant m))).coeff d =
      Types.score (h.board.representation c h.labels d).start a :=
  Board.coefficient c h.labels hi h.locality a ha d

end Forest

end Collisions

end
end CommutingLifts
