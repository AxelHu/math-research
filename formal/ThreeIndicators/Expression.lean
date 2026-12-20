import Mathlib.Data.Nat.Bitwise

/-!
Positive expressions over the two variables, and the two square roots.
Four nonnegative integer coefficients keep the basis 1, √2, √3, √6.
-/

namespace ThreeIndicators

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Four.add (x y : Four) : Four :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def Four.mul (x y : Four) : Four :=
  ⟨x.a*y.a + 2*x.b*y.b + 3*x.c*y.c + 6*x.d*y.d,
    x.a*y.b + x.b*y.a + 3*(x.c*y.d + x.d*y.c),
    x.a*y.c + x.c*y.a + 2*(x.b*y.d + x.d*y.b),
    x.a*y.d + x.d*y.a + x.b*y.c + x.c*y.b⟩

inductive Formula where
  | scalar (n : ℕ)
  | gap₁
  | gap₂
  | root₂
  | root₃
  | plus (p q : Formula)
  | times (p q : Formula)

namespace Formula

instance (n : ℕ) : OfNat Formula n := ⟨scalar n⟩
instance : Add Formula := ⟨plus⟩
instance : Mul Formula := ⟨times⟩

def sq (x : Formula) := x * x
def cube (x : Formula) := x * x * x

def deg : Formula → ℕ
  | scalar _ | root₂ | root₃ => 0
  | gap₁ | gap₂ => 1
  | plus p q => max p.deg q.deg
  | times p q => p.deg + q.deg

def count (u v : ℕ) : Formula → Four
  | scalar n => ⟨n,0,0,0⟩
  | gap₁ => ⟨u,0,0,0⟩
  | gap₂ => ⟨v,0,0,0⟩
  | root₂ => ⟨0,1,0,0⟩
  | root₃ => ⟨0,0,1,0⟩
  | plus p q => (count u v p).add (count u v q)
  | times p q => (count u v p).mul (count u v q)

end Formula

/-- Common bits can be removed from both sides of a coefficient
comparison before rounding the square roots. -/
def trim (x y : ℕ) : ℕ := x - (x &&& y)

def lower (x y : Four) : ℕ :=
  100000000000000000000 * trim x.a y.a +
  141421356237309504880 * trim x.b y.b +
  173205080756887729352 * trim x.c y.c +
  244948974278317809819 * trim x.d y.d

def upper (x y : Four) : ℕ :=
  100000000000000000000 * trim x.a y.a +
  141421356237309504881 * trim x.b y.b +
  173205080756887729353 * trim x.c y.c +
  244948974278317809820 * trim x.d y.d

def weightBound (x : Four) : ℕ :=
  100000000000000000000 * x.a +
  141421356237309504881 * x.b +
  173205080756887729353 * x.c +
  244948974278317809820 * x.d

def radix (w : ℕ) := 1 <<< (w+1)
def top (w : ℕ) := 1 <<< w
def markers (w n : ℕ) :=
  top w * (((1 <<< ((w+1)*n))-1) / (radix w-1))

def validSlots (w n x y : ℕ) : Bool :=
  let m := markers w n
  ((m + x - y) &&& m) == m

def valid (w stride : ℕ) (p q : Formula) : Bool :=
  let b := radix w
  let x := p.count b (1 <<< ((w+1)*stride))
  let y := q.count b (1 <<< ((w+1)*stride))
  decide (p.deg < stride) && decide (q.deg < stride) &&
    decide (weightBound (p.count 1 1) < top w) &&
    decide (weightBound (q.count 1 1) < top w) &&
    validSlots w (stride*stride) (lower x y) (upper y x)

end ThreeIndicators
