module
public import CommutingLifts.GraphicCutsTripods

/-!
# The rank test from actual collinearities in triangular and concurrent grids
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Grid

variable {K : Type*} [Field K]

structure Triple (K : Type*) where
  x : K
  y : K
  z : K

def incidence (l p : Triple K) : K := l.x * p.x + l.y * p.y + l.z * p.z

def det (p q r : Triple K) : K :=
  p.x*(q.y*r.z-q.z*r.y) - p.y*(q.x*r.z-q.z*r.x) + p.z*(q.x*r.y-q.y*r.x)

def transverse (p q r : Fin 3 → Triple K) : Tests :=
  fun i j k => det (p i) (q j) (r k) = 0

def atX (l : Triple K) : Triple K := ⟨0,l.z,-l.y⟩
def atY (l : Triple K) : Triple K := ⟨-l.z,0,l.x⟩
def atZ (l : Triple K) : Triple K := ⟨l.y,-l.x,0⟩

theorem on_lines (l : Triple K) :
    incidence l (atX l) = 0 ∧ incidence l (atY l) = 0 ∧ incidence l (atZ l) = 0 := by
  simp only [incidence,atX,atY,atZ]
  exact ⟨by ring, by ring, by ring⟩

def triangle (l : Fin 3 → Triple K) :=
  transverse (atX ∘ l) (atY ∘ l) (atZ ∘ l)

theorem triple_eq (l : Fin 3 → Triple K) (i j k : Fin 3) :
    triangle l i j k ↔ (l i).z * (l j).x * (l k).y = (l i).y * (l j).z * (l k).x := by
  unfold triangle transverse
  simp only [Function.comp_apply,atX,atY,atZ,det]
  constructor <;> intro h <;> linear_combination h

theorem triangle_positive (l : Fin 3 → Triple K)
    (h : ∀ i, (l i).x ≠ 0 ∧ (l i).y ≠ 0 ∧ (l i).z ≠ 0)
    (hm : ¬ All (triangle l)) :
    6 + more (triangle l) < 8 + (2 + parts (triangle l)) := by
  have n (i j k : Fin 3) : (l i).z * (l j).x * (l k).y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (h i).2.2 (h j).1) (h k).2.1
  apply positive _ _ hm
  · simp only [triple_eq]
    apply mul_closed (n _ _ _) (n _ _ _) (n _ _ _)
    ring
  · simp only [triple_eq]
    apply mul_closed (n _ _ _) (n _ _ _) (n _ _ _)
    ring

def affine (u v : K) : Triple K := ⟨u,v,1⟩

def concurrent (t : K) (x y : Fin 3 → K) :=
  transverse (fun i => affine (x i) 0) (fun i => affine (y i) 1)
    (fun i => affine ((1-t)*x i + t*y i) t)

theorem concurrent_eq (t : K) (x y : Fin 3 → K) :
    concurrent t x y = parallel (fun i => (1-t)*x i) (fun i => t*y i) := by
  funext i j k
  apply propext
  simp only [concurrent, transverse, affine, det, parallel]
  constructor <;> intro h <;> linear_combination h

theorem concurrent_positive [CharZero K] (t : K) (x y : Fin 3 → K)
    (ht : t ≠ 1) (hx : x 0 ≠ x 1) :
    6 + more (concurrent t x y) < 8 + (2 + parts (concurrent t x y)) := by
  rw [concurrent_eq]
  exact pencil (fun e => hx (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) e))

/-- Pair the first four lines and fix the intersection P of the other two.
One of the three resulting determinants must be nonzero. -/
theorem one_missing [CharZero K] (P : Triple K) (h : ¬(P.x = 0 ∧ P.y = 0 ∧ P.z = 0)) :
    det ⟨0,0,1⟩ ⟨1,-1,0⟩ P ≠ 0 ∨ det ⟨1,0,0⟩ ⟨0,1,-1⟩ P ≠ 0 ∨
      det ⟨0,1,0⟩ ⟨-1,0,1⟩ P ≠ 0 := by
  rcases diagonal P.x P.y P.z h with a|b|c
  · left
    intro e
    apply a
    unfold det at e
    linear_combination e
  · right; left
    intro e
    apply b
    unfold det at e
    linear_combination e
  · right; right
    intro e
    apply c
    unfold det at e
    linear_combination e

end Grid

end GraphicCuts

end
end CommutingLifts
