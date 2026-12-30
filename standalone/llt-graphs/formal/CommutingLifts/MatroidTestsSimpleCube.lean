module
public import CommutingLifts.MatroidTestsPlaced
public import CommutingLifts.CollisionsLabelCarry

/-!
# From numerical exponents on multiplicity-free pairs to grouped mixed positivity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Equiv Matrix Coordinate Stock Restrictions Cube Cube.Vertex
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Collisions.Motion.Arrow Collisions.Staircase Collisions.Forest
attribute [local instance high] Collisions.Split.regionEq


variable {I : Type u} [LinearOrder I] {s n d : ℕ}
    {A : Vertex n → Labelled I} {c : I → Clr s} {T : Groups s n}

/-- Conditions on the one-piece LLT polynomials and the exponents of
the two-piece Schur coefficients only. Each edge removes a change. -/
structure SimpleCube (A : Vertex n → Labelled I) (c : I → Clr s) (T : Groups s n) : Prop where
  single : ∀ x, SameSingles (A (initial n)) (A x)
  simple : ∀ d, (A (initial n)).Simple d
  later : ∀ {i x y}, Cube.Edge i x y → ∀ d, (A x).Order (A y) d
  fixed : ∀ {i x y}, Cube.Edge i x y → ∀ d, ¬Affected c T i d → (A y).Order (A x) d

namespace SimpleCube

variable (h : SimpleCube A c T)

include h in
theorem common (x y : Vertex n) : SameSingles (A x) (A y) :=
  SameSingles.chain (SameSingles.flip (h.single x)) (h.single y)

include h in
theorem simple_at (x : Vertex n) (d : Bridge.Edge I) : (A x).Simple d :=
  transfer (h.common x _) d (h.simple d)

variable [Fintype I]

def identify (h : SimpleCube A c T) (x : Vertex n) :
    (A (initial n)).Identification (A x) ℚ :=
  Classical.choice (Labelled.identify _ _ (h.single x))

def link (h : SimpleCube A c T) (x y : Vertex n) :=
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

theorem locality : Changes.Local h.board c T := by
  intro i x y e π ht
  let F := h.link x y
  exact ⟨F.reverse.mat,F.unchanged (h.common x y) (h.simple_at y) c π
    (fun d hd => h.fixed e d (outside ht hd)),F.inv,F.rev⟩

def labels : h.board.Labels (A (initial n)).V where
  e x := (h.identify x).e
  act {_ x y} _ σ := by
    change (h.link x y).mat * _ = _ * (h.link x y).mat
    have he := inverse_action (h.identify x).inv (h.identify x).rev ((h.identify x).action_eq σ)
    rw [h.matrix,Matrix.mul_assoc,he,← Matrix.mul_assoc,(h.identify y).action_eq,Matrix.mul_assoc]


variable (B C : Graphic s d)

include h in
theorem positive (hi : T.Independent B) (m : ℕ) :
    Positive (Fintype.card (A (initial n)).V) (Changes.mixed A c B m) :=
  Changes.positive c B h.labels hi h.locality m

include h in
theorem compare (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hi : T.Independent C) (m : ℕ) :
    Positive (Fintype.card (A (initial n)).V) (Changes.mixed A c B m - Changes.mixed A c C m) :=
  Changes.comparison c B C h.labels hw hi h.locality m

end SimpleCube

end MatroidTests

end
end CommutingLifts
