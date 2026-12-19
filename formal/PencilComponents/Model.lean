import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! An eight-dimensional coordinate algebra for the square of a binary
cubic. In order the basis is 1, a, b, c, d, ac, ad, bd. -/
namespace PencilComponents.Cubic

def Model (K : Type*) := Fin 8 → K

namespace Model
variable {K : Type*} [CommRing K]

def coord (x : Model K) : Fin 8 → K := x

def unit (K : Type*) [CommRing K] : Model K := ![1,0,0,0,0,0,0,0]

def times (x y : Model K) : Model K :=
  let v := coord x
  let w := coord y
  ![v 0*w 0,
    v 0*w 1+v 1*w 0, v 0*w 2+v 2*w 0,
    v 0*w 3+v 3*w 0, v 0*w 4+v 4*w 0,
    v 0*w 5+v 5*w 0+v 1*w 3+v 3*w 1-2*v 2*w 2,
    v 0*w 6+v 6*w 0+v 1*w 4+v 4*w 1-v 2*w 3-v 3*w 2,
    v 0*w 7+v 7*w 0+v 2*w 4+v 4*w 2-2*v 3*w 3]

instance : AddCommGroup (Model K) := inferInstanceAs (AddCommGroup (Fin 8 → K))

omit [CommRing K] in
@[ext] theorem ext {x y : Model K} (h : ∀ i, coord x i = coord y i) : x = y :=
  funext h

@[simp] theorem coord_add (x y : Model K) (i : Fin 8) :
    coord (x+y) i = coord x i + coord y i := rfl

@[simp] theorem coord_zero (i : Fin 8) : coord (0 : Model K) i = 0 := rfl

set_option maxHeartbeats 800000 in
instance : CommRing (Model K) where
  one := unit K
  mul := times
  mul_assoc x y z := by
    change times (times x y) z = times x (times y z)
    ext i
    fin_cases i <;> simp [times, coord] <;> ring
  mul_comm x y := by
    change times x y = times y x
    ext i
    fin_cases i <;> simp [times, coord] <;> ring
  one_mul x := by
    change times (unit K) x = x
    ext i
    fin_cases i <;> simp [times, unit, coord]
  mul_one x := by
    change times x (unit K) = x
    ext i
    fin_cases i <;> simp [times, unit, coord]
  left_distrib x y z := by
    change times x (y+z) = times x y + times x z
    ext i
    fin_cases i <;> simp [times] <;> simp [coord] <;> ring
  right_distrib x y z := by
    change times (x+y) z = times x z + times y z
    ext i
    fin_cases i <;> simp [times] <;> simp [coord] <;> ring
  zero_mul x := by
    change times 0 x = 0
    ext i
    fin_cases i <;> simp [times] <;> simp [coord]
  mul_zero x := by
    change times x 0 = 0
    ext i
    fin_cases i <;> simp [times] <;> simp [coord]

end Model
end PencilComponents.Cubic
