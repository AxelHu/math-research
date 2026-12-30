module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Logarithmic tensor prices

The intended monoid consists of nonzero tensors modulo local isometries,
with multiplication grouping registers by party. The relation `sum x y z`
means compatible representatives of x,y have sum representing z.
Zero sums can be omitted, since the norm inequality for them is automatic.
`step` describes local contractions. `lower x` is a product-coordinate
lower bound, and `scale r x` multiplies a representative by exp r.
-/

@[expose] public section
namespace PhasePrices

open Real

structure Model (T : Type*) [CommMonoid T] where
  step : T → T → Prop
  sum : T → T → T → Prop
  scale : ℝ → T → T
  lower : T → ℝ
  step_mul (a : T) {x y : T} : step x y → step (a * x) (a * y)
  sum_mul (a : T) {x y z : T} : sum x y z → sum (a * x) (a * y) (a * z)
  scale_mul (r : ℝ) (a x : T) : scale r (a * x) = a * scale r x
  project (x : T) : step x (scale (lower x) 1)

variable {T : Type*} [CommMonoid T]

structure Gauge (S : Model T) (f : T → ℝ) : Prop where
  unit : f 1 = 0
  sub (x y : T) : f (x * y) ≤ f x + f y
  mono {x y : T} : S.step x y → f y ≤ f x
  scale (r : ℝ) (x : T) : f (S.scale r x) = r + f x
  tri {x y z : T} : S.sum x y z → exp (f z) ≤ exp (f x) + exp (f y)

def Stable (f : T → ℝ) : Prop := ∀ x : T, ∀ n : ℕ, f (x ^ n) = n * f x

def AdditivePrice (f : T → ℝ) : Prop := ∀ x y : T, f (x * y) = f x + f y

structure Price (S : Model T) (f : T → ℝ) : Prop extends Gauge S f where
  mul : AdditivePrice f

theorem Gauge.bound {S : Model T} {f : T → ℝ} (h : Gauge S f) (x : T) :
    S.lower x ≤ f x := by
  simpa only [h.scale, h.unit, add_zero] using h.mono (S.project x)

end PhasePrices
