module

public import NormDual.Extension

/-! The price of a linear combination of allowed local operations. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- One-shot logarithmic cost. Covering every tensor by a finite sum is
    the finiteness assumption implicit in requiring real values. -/
structure Cost (S : Model T) (c : T → T → ℝ) : Prop where
  self (x : T) : c x x = 0
  serial (x y z : T) : c x z ≤ c x y + c y z
  parallel (x y u v : T) : c (x * u) (y * v) ≤ c x y + c u v
  mono (a : T) {x y : T} : S.step x y → c a y ≤ c a x
  scale (r : ℝ) (a x : T) : c a (S.scale r x) = r + c a x
  tri (a : T) {x y z : T} :
    S.sum x y z → exp (c a z) ≤ exp (c a x) + exp (c a y)

namespace Cost
variable {c : T → T → ℝ}

def both (c : T → T → ℝ) (x : T × T) : ℝ := c x.1 x.2

/-- Price overhead of preparing and discarding a common auxiliary input. -/
theorem setup (h : Cost S c) (a b x y : T) :
    c a b ≤ c 1 x + c (a * x) (b * y) + c y 1 := by
  have h₁ : c a (a * x) ≤ c 1 x := by
    simpa only [mul_one, h.self, zero_add] using h.parallel a a 1 x
  have h₂ : c (b * y) b ≤ c y 1 := by
    simpa only [mul_one, h.self, zero_add] using h.parallel b b y 1
  linarith [h.serial a (a*x) b, h.serial (a*x) (b*y) b]

/-- Encoding an input-output pair as an object lets the same Fekete
    argument treat the output triangle inequality and the product law. -/
def arrows (S : Model T) (c : T → T → ℝ) (h : Cost S c) : Model (T × T) where
  step x y := ∀ a b, c (a * y.1) (b * y.2) ≤ c (a * x.1) (b * x.2)
  sum x y z := x.1 = z.1 ∧ y.1 = z.1 ∧ S.sum x.2 y.2 z.2
  scale r x := (x.1, S.scale r x.2)
  lower x := -c 1 x.1 - c x.2 1
  step_mul t x y e := by
    intro a b
    simpa only [Prod.fst_mul, Prod.snd_mul, mul_assoc] using e (a * t.1) (b * t.2)
  sum_mul t x y z e := by
    exact ⟨congrArg (t.1 * ·) e.1, congrArg (t.1 * ·) e.2.1, S.sum_mul t.2 e.2.2⟩
  scale_mul r a x := Prod.ext rfl (S.scale_mul r a.2 x.2)
  project x := by
    intro a b
    change c (a * 1) (b * S.scale _ 1) ≤ _
    rw [← S.scale_mul, mul_one, mul_one, h.scale]
    linarith [h.setup a b x.1 x.2]

theorem arrow_gauge (h : Cost S c) : Gauge (arrows S c h) (both c) where
  unit := h.self _
  sub x y := h.parallel x.1 x.2 y.1 y.2
  mono {x y} e := by simpa only [one_mul, both] using e 1 1
  scale r x := h.scale r x.1 x.2
  tri {x y z} e := by
    obtain ⟨hx,hy,hs⟩ := e
    unfold both
    rw [hx, hy]
    exact h.tri _ hs

end Cost

end PhasePrices
