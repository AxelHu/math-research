import CutOverlaps.CutScalar

/-! The actual tuple, its Euclidean sum, and the
one-coordinate readings used for scalar tests. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Narrow

variable {K : Type*} {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K))

def component (i : Fin m) (k : K) (x : Samples p) := (p i).value (x i) k

def coordinate (v : Fin m × K) := component p v.1 v.2

def rest (i : Fin m) (k : K) (x : Samples p) :=
  ∑ j ∈ univ.erase i, component p j k x

def tuple (x : Samples p) := fun i => (p i).value (x i)

theorem read (x y : Samples p) (h : ∀ v, coordinate p v x = coordinate p v y) :
    y ∈ (label (tuple p)).atPoint x := by
  change tuple p y = tuple p x
  funext i
  exact PiLp.ext fun k => (h (i,k)).symm

theorem stable : Stable (rectangle p) (coordinate p) := by
  intro C ok v t
  have one (x y : Samples p) (i : Fin m) :
      coordinate p v (replace p i x y) = coordinate p v x ∨
        coordinate p v (replace p i x y) = coordinate p v y := by
    by_cases e : v.1 = i
    · right
      subst i
      simp [coordinate,component,replace]
    left
    simp [coordinate,component,replace,e]
  constructor
  · intro i x hx y hy
    refine ⟨ok i _ hx.1 _ hy.1,?_⟩
    rcases one x y i with eq|eq
    · exact eq.le.trans hx.2
    exact eq.le.trans hy.2
  intro i x hx y hy
  refine ⟨ok i _ hx.1 _ hy.1,?_⟩
  rcases one x y i with eq|eq
  · exact fun h => hx.2 (eq.ge.trans h)
  exact fun h => hy.2 (eq.ge.trans h)

theorem independent {C : Set (Samples p)} (ok : rectangle p C)
    (i : Fin m) (k : K) : apart (copies p) C (component p i k) (rest p i k) := by
  apply factor p ok i
  · intro x y
    simp [component,replace]
  intro x y
  exact sum_congr rfl fun j hj => by simp [component,replace,(mem_erase.mp hj).1]

end CutOverlaps.Dictionary.Narrow
