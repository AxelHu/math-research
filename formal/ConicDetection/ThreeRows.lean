import ConicDetection.Projective
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-row identities on two triples of points

The triples need only be internally distinct. In particular one may
use overlapping triples for a five-site witness.
-/

namespace ConicDetection.Three

open PhaseDetection.Refinement

variable {F : Type*} [Field F]

abbrev Line (F : Type*) := F × F

def det (u v : Line F) : F := u.1 * v.2 - u.2 * v.1

def product (u v : Line F) : Quad F := (u.1*v.1, u.1*v.2+u.2*v.1, u.2*v.2)

def basis (p : Option F) : Line F := (-second p, first p)

def atPoint (u : Line F) (p : Option F) := u.1 * first p + u.2 * second p

theorem eval_product (u v : Line F) (p : Option F) :
    eval p (product u v) = atPoint u p * atPoint v p := by
  cases p <;> simp [product, atPoint, first, second]; ring

private theorem basis_ne {x y : Option F} (h : x ≠ y) : det (basis x) (basis y) ≠ 0 := by
  have he : det (basis x) (basis y) = -bracket x y := by
    simp [basis, det, bracket]
    ring
  simp [he, h]

/-- Scale the three vanishing lines to sum to zero. -/
def lines (p : Fin 3 → Option F) : Fin 3 → Line F :=
  let r := basis ∘ p
  ![det (r 1) (r 2) • r 0, det (r 2) (r 0) • r 1, det (r 0) (r 1) • r 2]

theorem lines_sum (p : Fin 3 → Option F) :
    lines p 2 = -lines p 0 - lines p 1 := by
  ext <;> simp [lines,det] <;> ring

theorem lines_at (p : Fin 3 → Option F) (i : Fin 3) :
    atPoint (lines p i) (p i) = 0 := by
  have he (k : F) (t : Option F) : atPoint (k • basis t) t = 0 := by
    simp [atPoint, basis]
    ring
  fin_cases i <;> exact he _ _

theorem det_lines {p : Fin 3 → Option F} (hp : Function.Injective p) :
    det (lines p 0) (lines p 1) ≠ 0 := by
  have he : det (lines p 0) (lines p 1) =
      det (basis (p 1)) (basis (p 2)) * det (basis (p 2)) (basis (p 0)) *
        det (basis (p 0)) (basis (p 1)) := by
    simp [lines,det]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (basis_ne (hp.ne (by decide : (1 : Fin 3) ≠ 2)))
    (basis_ne (hp.ne (by decide : (2 : Fin 3) ≠ 0))))
      (basis_ne (hp.ne (by decide : (0 : Fin 3) ≠ 1)))

def input (L R : Fin 3 → Line F) (i : Fin 3) := product (L i) (R i)

def output (L R : Fin 3 → Line F) (j : Fin 3) :=
  product (L 0) (R 0) - product (L (-j)) (R j)

variable {L R : Fin 3 → Line F}

theorem factor (hL : L 2 = -L 0 - L 1) (hR : R 2 = -R 0 - R 1)
    (i j : Fin 3) :
    input L R i - output L R j = product (L (i-j)) (R (i+j)) := by
  have h1 : -(1 : Fin 3) = 2 := by decide
  have h2 : -(2 : Fin 3) = 1 := by decide
  have h12 : (1 : Fin 3) - 2 = 2 := by decide
  have h21 : (2 : Fin 3) - 1 = 1 := by decide
  have s11 : (1 : Fin 3) + 1 = 2 := by decide
  have s12 : (1 : Fin 3) + 2 = 0 := by decide
  have s21 : (2 : Fin 3) + 1 = 0 := by decide
  have s22 : (2 : Fin 3) + 2 = 1 := by decide
  fin_cases i <;> fin_cases j <;>
    simp [input, output, h1, h2, h12, h21, s11, s12, s21, s22, hL, hR] <;>
    ext <;> simp [product] <;> ring

theorem defect_value (hL : L 2 = -L 0 - L 1) (hR : R 2 = -R 0 - R 1) :
    defect (phase F) (input L R) (output L R) = 2 * det (L 0) (L 1) * det (R 0) (R 1) := by
  have h1 : -(1 : Fin 3) = 2 := by decide
  have h2 : -(2 : Fin 3) = 1 := by decide
  simp [defect, Fin.sum_univ_three, input, output, product, h1, h2, hL, hR, det]
  ring

abbrev Index := Fin 3 ⊕ Fin 3

def wiring : Index → Equiv.Perm (Fin 3)
  | .inl h => Equiv.addRight h
  | .inr h => Equiv.subLeft h

theorem matched (p q : Fin 3 → Option F) :
    Match (read (Sum.elim p q)) wiring wiring
      (input (lines p) (lines q)) (output (lines p) (lines q)) := by
  intro t j
  rw [and_self]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub, factor (lines_sum p) (lines_sum q)]
  cases t with
  | inl h =>
    change eval (p h) (product (lines p (j+h-j)) _) = 0
    rw [eval_product, add_sub_cancel_left, lines_at, zero_mul]
  | inr h =>
    change eval (q h) (product _ (lines q (h-j+j))) = 0
    rw [eval_product, sub_add_cancel, lines_at, mul_zero]

/-- An explicit test effective on any two internally distinct triples. -/
theorem detects [Fintype F] {ψ : AddChar F ℂ} (hF : ringChar F ≠ 2)
    (hψ : ψ.IsPrimitive) {p q : Fin 3 → Option F} (hp : Function.Injective p)
    (hq : Function.Injective q) : Effective (Sum.elim p q) wiring wiring ψ := by
  refine (effective_iff hF hψ).mpr ⟨_, _, matched p q, ?_⟩
  rw [defect_value (lines_sum p) (lines_sum q)]
  exact mul_ne_zero (mul_ne_zero (Ring.two_ne_zero hF) (det_lines hp)) (det_lines hq)

end ConicDetection.Three
