import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# A four-row identity on the twelfth roots of unity

Four integer coordinates represent a polynomial in a distinguished root
of X⁴ - X² + 1. The equality tests below use Lean's kernel reduction.
They require neither primality certificates nor a numerical approximation.
-/

namespace HighDegree.Twelve

structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def add (x y : C) : C := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def neg (x : C) : C := ⟨-x.a, -x.b, -x.c, -x.d⟩

def mul (x y : C) : C :=
  let e := x.b*y.d + x.c*y.c + x.d*y.b
  let f := x.c*y.d + x.d*y.c
  let g := x.d*y.d
  ⟨x.a*y.a-e-g, x.b*y.a+x.a*y.b-f,
   x.c*y.a+x.b*y.b+x.a*y.c+e, x.d*y.a+x.c*y.b+x.b*y.c+x.a*y.d+f⟩

variable {K : Type*} [CommRing K] (w : K)

def val (x : C) : K := (x.a : K) + x.b*w + x.c*w^2 + x.d*w^3

theorem val_add (x y : C) : val w (add x y) = val w x + val w y := by
  simp only [val, add, Int.cast_add]
  ring

theorem val_neg (x : C) : val w (neg x) = -val w x := by
  simp only [val, neg, Int.cast_neg]
  ring

theorem val_mul (hw : w^4 - w^2 + 1 = 0) (x y : C) :
    val w (mul x y) = val w x * val w y := by
  simp only [val, mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -((x.b : K)*y.d + (x.c : K)*y.c + (x.d : K)*y.b +
    (x.d : K)*y.d + ((x.c : K)*y.d + (x.d : K)*y.c)*w + (x.d : K)*y.d*w^2) * hw

def power : ℕ → C
  | 0 => ⟨1,0,0,0⟩
  | n+1 => mul (power n) ⟨0,1,0,0⟩

theorem val_power (hw : w^4 - w^2 + 1 = 0) (n : ℕ) :
    val w (power n) = w^n := by
  induction n with
  | zero => simp [power, val]
  | succ n ih =>
    rw [power, val_mul w hw, ih, pow_succ]
    simp [val]

abbrev Row := Fin 4 → C

def X : Fin 4 → Row :=
  ![![⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩],
    ![⟨-3,-3,3,3⟩, ⟨-6,0,6,6⟩, ⟨-6,-6,0,6⟩, ⟨-3,-3,3,3⟩],
    ![⟨0,-1,-3,-4⟩, ⟨-7,-3,5,6⟩, ⟨-6,-5,3,7⟩, ⟨4,3,1,0⟩],
    ![⟨-3,-4,0,-1⟩, ⟨-1,0,2,3⟩, ⟨-3,-2,0,1⟩, ⟨1,0,4,3⟩]]

def Y : Fin 4 → Row :=
  ![![⟨0,0,0,-3⟩, ⟨0,3,3,3⟩, ⟨-3,-3,-3,0⟩, ⟨3,0,0,0⟩],
    ![⟨-3,-1,3,2⟩, ⟨-7,-3,5,6⟩, ⟨-6,-5,3,7⟩, ⟨-2,-3,1,3⟩],
    ![⟨-3,-4,0,2⟩, ⟨-1,0,2,3⟩, ⟨-3,-2,0,1⟩, ⟨-2,0,4,3⟩],
    ![⟨0,-3,-3,-3⟩, ⟨-6,-3,3,3⟩, ⟨-3,-3,3,6⟩, ⟨3,3,3,0⟩]]

def pi : Fin 12 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![1,3,0,2],
    ![3,0,1,2],
    ![1,2,3,0],
    ![3,0,2,1],
    ![2,0,1,3],
    ![2,3,0,1],
    ![1,2,3,0],
    ![2,1,0,3],
    ![3,1,2,0]]

theorem pi_bijective (k : Fin 12) : Function.Bijective (pi k) := by
  revert k
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

def cubic (r : Row) (z : C) : C :=
  add (r 0) (mul z (add (r 1) (mul z (add (r 2) (mul z (r 3))))))

def eval (r : Row) (z : K) : K :=
  val w (r 0) + val w (r 1)*z + val w (r 2)*z^2 + val w (r 3)*z^3

theorem val_cubic (hw : w^4 - w^2 + 1 = 0) (r : Row) (z : C) :
    val w (cubic r z) = eval w r (val w z) := by
  simp only [cubic, val_add, val_mul w hw, eval]
  ring

set_option maxHeartbeats 1200000 in
private theorem table : ∀ k : Fin 12, ∀ j : Fin 4,
    cubic (X (pi k j)) (power k.val) = cubic (Y j) (power k.val) := by
  decide +kernel

theorem matched (hw : w^4 - w^2 + 1 = 0) (k : Fin 12) (j : Fin 4) :
    eval w (X (pi k j)) (w^k.val) = eval w (Y j) (w^k.val) := by
  have h := congrArg (val w) (table k j)
  simpa only [val_cubic w hw, val_power w hw] using h

end HighDegree.Twelve
