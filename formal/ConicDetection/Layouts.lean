import ConicDetection.Conic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The five normalized four-row layouts

Each row in 'forward' is a permutation in input-to-output notation.
The corresponding paired test uses its inverse. 'Chart' gives the
cleared equations so that every statement is polynomial in the sites.
-/

namespace ConicDetection.Four

open PhaseDetection.Refinement

inductive Layout
  | H | N | I | J | K
  deriving DecidableEq

/-- Each entry lists the four output indices at one of the eight sites. -/
def forward : Layout → Fin 8 → Fin 4 → Fin 4
  | .H => ![![0,1,2,3], ![0,1,3,2], ![1,0,2,3], ![1,0,3,2],
            ![2,3,0,1], ![2,3,1,0], ![3,2,0,1], ![3,2,1,0]]
  | .N => ![![0,1,2,3], ![0,1,3,2], ![1,0,2,3], ![1,2,3,0],
            ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,2,0,1]]
  | .I => ![![0,1,2,3], ![0,1,3,2], ![1,2,0,3], ![1,2,3,0],
            ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1]]
  | .J => ![![0,1,2,3], ![0,1,3,2], ![1,2,0,3], ![1,3,2,0],
            ![2,0,3,1], ![2,3,0,1], ![3,0,1,2], ![3,2,1,0]]
  | .K => ![![0,1,2,3], ![0,2,3,1], ![1,0,3,2], ![1,3,2,0],
            ![2,0,1,3], ![2,3,0,1], ![3,1,0,2], ![3,2,1,0]]

private theorem bijective (l : Layout) (t : Fin 8) : Function.Bijective (forward l t) := by
  apply Finite.injective_iff_bijective.mp
  cases l <;> fin_cases t <;> unfold Function.Injective <;> decide

noncomputable def wire (l : Layout) (t : Fin 8) : Equiv.Perm (Fin 4) :=
  (Equiv.ofBijective _ (bijective l t)).symm

/-- Every pair of opposite rows is assigned exactly two sites. -/
theorem meetings (l : Layout) (i j : Fin 4) :
    (Finset.univ.filter fun t => forward l t i = j).card = 2 := by
  cases l <;> fin_cases i <;> fin_cases j <;> decide

variable {F : Type*} [Field F]

structure Sites (F : Type*) where
  a : F
  b : F
  c : F
  d : F
  e : F

def Sites.aff (q : Sites F) : Fin 7 → F := ![0, 1, q.a, q.b, q.c, q.d, q.e]

def Sites.pts (q : Sites F) : Fin 8 → Option F :=
  Fin.cons none (fun j => some (q.aff j))

def Good (q : Sites F) : Prop := Function.Injective q.pts

theorem Good.affine {q : Sites F} (h : Good q) {i j : Fin 7} (hij : i ≠ j) :
    q.aff i ≠ q.aff j := by
  intro he
  apply hij
  apply Fin.succ_injective
  apply h
  simp [Sites.pts, he]

def Chart (l : Layout) (q : Sites F) : Prop :=
  let ⟨a,b,c,d,e⟩ := q
  match l with
  | .H => d = 2*a-c ∧ e*(2*b-1) = b
  | .N => False
  | .I => a = b*c ∧ a = d*e ∧ d*(c+(c-2)*e) = c^2-e
  | .J => a = b*d ∧ c*(b*d-2*d+1) = d*(b-d) ∧ e*(b*d-2*b+1) = b*(d-b)
  | .K => a*c = c+c*e-e ∧ b*e = e+c*e-c ∧ d = c+e-c*e

def Meets (l : Layout) (q : Sites F) (X Y : Fin 4 → Quad F) : Prop :=
  ∀ t i, eval (q.pts t) (X i) = eval (q.pts t) (Y (forward l t i))

theorem meets_iff (l : Layout) (q : Sites F) (X Y : Fin 4 → Quad F) :
    Meets l q X Y ↔ Match (read q.pts) (wire l) (wire l) X Y := by
  constructor
  · intro h t i
    have he := (h t (wire l t i)).symm
    have hu : forward l t (wire l t i) = i :=
      (Equiv.ofBijective _ (bijective l t)).apply_symm_apply i
    rw [hu] at he
    exact ⟨he, he⟩
  · intro h t i
    have he := (h t (forward l t i)).1.symm
    have hu : wire l t (forward l t i) = i :=
      (Equiv.ofBijective _ (bijective l t)).symm_apply_apply i
    rw [hu] at he
    exact he

/-- Finite sites used for the cells i0 with i positive, numbered from zero at t=0. -/
def leftPair : Layout → Fin 3 → Fin 7 × Fin 7
  | .H => ![(1,2), (3,5), (4,6)]
  | .N => ![(1,5), (3,6), (2,4)]
  | .I => ![(5,6), (1,3), (2,4)]
  | .J => ![(3,5), (1,4), (2,6)]
  | .K => ![(1,3), (4,5), (2,6)]

/-- The cells 0j with j positive are common to all layouts. -/
def rightPair : Fin 3 → Fin 7 × Fin 7 := ![(1,2), (3,4), (5,6)]

theorem left_hits (l : Layout) (i : Fin 3) :
    (leftPair l i).1 ≠ (leftPair l i).2 ∧
    forward l (leftPair l i).1.succ i.succ = 0 ∧
    forward l (leftPair l i).2.succ i.succ = 0 := by
  cases l <;> fin_cases i <;> decide

theorem right_hits (l : Layout) (i : Fin 3) :
    (rightPair i).1 ≠ (rightPair i).2 ∧
    forward l (rightPair i).1.succ 0 = i.succ ∧
    forward l (rightPair i).2.succ 0 = i.succ := by
  cases l <;> fin_cases i <;> decide

def poly (q : Sites F) (p : Fin 7 × Fin 7) := chord (q.aff p.1) (q.aff p.2)

def axis (s : F) : Quad F := (0,s,0)

def inputs (l : Layout) (q : Sites F) (s : F) (h : Fin 3 → F) : Fin 4 → Quad F :=
  Fin.cons (axis s) (fun i => h i • poly q (leftPair l i))

def outputs (q : Sites F) (s : F) (h : Fin 3 → F) : Fin 4 → Quad F :=
  Fin.cons 0 (fun i => axis s + h i • poly q (rightPair i))

def Fits (l : Layout) (q : Sites F) (s : F) (h : Fin 3 → F) : Prop :=
  Meets l q (inputs l q s h) (outputs q s h)

end ConicDetection.Four
