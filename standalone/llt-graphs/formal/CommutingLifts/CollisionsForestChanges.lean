module
public import CommutingLifts.CollisionsLabelCarry
public import CommutingLifts.CollisionsForestMixed

/-!
# Building every comparison in a realized cube by matching with a single reference tuple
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


def Across (c : I → Clr s) (p : Clr s × Clr s) (d : Bridge.Edge I) :=
  (c d.val.1 = p.1 ∧ c d.val.2 = p.2) ∨ (c d.val.1 = p.2 ∧ c d.val.2 = p.1)

theorem off_pair {p : Clr s × Clr s} {d : Bridge.Edge I} {π : Part s}
    (hc : ¬π p.1 p.2) (hj : Bridge.joins c π d) : ¬Across c p d := by
  unfold Bridge.joins at hj
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;> rw [h₁,h₂] at hj
  · exact hc hj
  · exact hc (π.symm hj)

/-- Conditions on the one-piece LLT polynomials and the exponents of
the two-piece Schur coefficients only. Each edge removes a change. -/
structure Changes (A : Vertex n → Labelled I) (c : I → Clr s) (E : Edges s n) : Prop where
  single : ∀ x, SameSingles (A (initial n)) (A x)
  simple : ∀ d, (A (initial n)).Simple d
  later : ∀ {i x y}, Edge i x y → ∀ d, (A x).Order (A y) d
  fixed : ∀ {i x y}, Edge i x y → ∀ d, ¬Across c (E i) d → (A y).Order (A x) d

namespace Changes

variable (h : Changes A c E)

include h in
theorem common (x y : Vertex n) : SameSingles (A x) (A y) :=
  SameSingles.chain (SameSingles.flip (h.single x)) (h.single y)

include h in
theorem simple_at (x : Vertex n) (d : Bridge.Edge I) : (A x).Simple d :=
  transfer (h.common x _) d (h.simple d)

variable [Fintype I]

def identify (h : Changes A c E) (x : Vertex n) :
    (A (initial n)).Identification (A x) ℚ :=
  Classical.choice (Labelled.identify _ _ (h.single x))

def link (h : Changes A c E) (x y : Vertex n) :=
  (h.identify x).reverse.trans (h.identify y)

theorem matrix (x y : Vertex n) :
    (h.link x y).mat = (h.identify y).mat * (h.identify x).reverse.mat :=
  Identification.trans_mat _ _

theorem via (x y z : Vertex n) :
    (h.link y z).mat * (h.link x y).mat = (h.link x z).mat := by
  rw [matrix,matrix,matrix,Matrix.mul_assoc,← Matrix.mul_assoc (h.identify y).reverse.mat,
    Identification.inv,Matrix.one_mul]

def board : Board A ℚ where
  mat {_ x y} _ := (h.link x y).mat
  forward {_ x y} e := (h.link x y).move (h.common x y) (h.simple_at y) (h.later e)
  squares {_ _ x y z w} _ _ _ _ := (h.via x y w).trans (h.via x z w).symm

theorem locality : h.board.Local c E := by
  intro i x y e π ht
  let F := h.link x y
  exact ⟨F.reverse.mat,F.unchanged (h.common x y) (h.simple_at y) c π
    (fun d hd => h.fixed e d (off_pair ht hd)),F.inv,F.rev⟩

def labels : h.board.Labels (A (initial n)).V where
  e x := (h.identify x).e
  act {_ x y} _ σ := by
    change (h.link x y).mat * _ = _ * (h.link x y).mat
    have he := inverse_action (h.identify x).inv (h.identify x).rev ((h.identify x).action_eq σ)
    rw [h.matrix,Matrix.mul_assoc,he,← Matrix.mul_assoc,(h.identify y).action_eq,Matrix.mul_assoc]

end Changes
end Forest

end Collisions

end
end CommutingLifts
