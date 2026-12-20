import DependentRotations.WeakFibers
import Mathlib.MeasureTheory.Group.Measure

/-!
# Trivializations of the cosets

The ambient group may include the count coordinates. A normalized
section of the label map identifies each coset with the kernel.
No topology or measure on the quotient is needed.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {G K I : Type*} [Group G] [Group K] [Group I] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ}

structure CosetData (K I : Type*) [Group K] [Group I] (μ : Measure G) (d : G → G → ℝ) where
  incl : G →* K
  label : K →* I
  lift : I → K
  injective : Function.Injective incl
  kernel : ∀ g, label (incl g) = 1
  exact_at : ∀ k, label k = 1 → ∃ g, incl g = k
  right_inv : ∀ i, label (lift i) = i
  lift_one : lift 1 = 1
  twist : K → G → G
  twist_eq : ∀ k g, incl (twist k g) = k * incl g * k⁻¹
  twist_mp : ∀ k, MeasurePreserving (twist k) μ μ
  twist_dist : ∀ k g h, d (twist k g) (twist k h) ≤ d g h

namespace CosetData
variable (c : CosetData K I μ d)

theorem has_shift (k : K) (i : I) :
    ∃ g, c.incl g = (c.lift (i*c.label k))⁻¹ * c.lift i * k := by
  apply c.exact_at
  simp only [map_mul, map_inv, c.right_inv]
  group

def shift (k : K) (i : I) := (c.has_shift k i).choose

def fiber (k : K) (i : I) (g : G) := c.shift k i * c.twist k⁻¹ g

theorem fiber_eq (k : K) (i : I) (g : G) :
    c.lift (i*c.label k) * c.incl (c.fiber k i g) = c.lift i * c.incl g * k := by
  rw [fiber, map_mul, shift, (c.has_shift k i).choose_spec, c.twist_eq]
  group

theorem fiber_incl (h : G) (i : I) (g : G) :
    c.fiber (c.incl h) i g = g*h := by
  apply c.injective
  apply mul_left_cancel (a := c.lift i)
  simpa only [c.kernel, mul_one, map_mul, mul_assoc] using c.fiber_eq (c.incl h) i g

theorem fiber_one (i : I) (g : G) : c.fiber 1 i g = g := by
  simpa only [map_one, mul_one] using c.fiber_incl 1 i g

theorem fiber_mul (k l : K) (i : I) (g : G) :
    c.fiber (k*l) i g = c.fiber l (i*c.label k) (c.fiber k i g) := by
  apply c.injective
  apply mul_left_cancel (a := c.lift (i*c.label (k*l)))
  rw [c.fiber_eq, map_mul, ← mul_assoc i, c.fiber_eq, c.fiber_eq]
  simp only [mul_assoc]

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

def flow : FiberFlow K I μ where
  index k := Equiv.mulRight (c.label k)
  fiber := c.fiber
  mp k i := (measurePreserving_mul_left μ (c.shift k i)).comp (c.twist_mp k⁻¹)
  index_one i := by change i*c.label 1 = i; simp
  fiber_one := c.fiber_one
  index_mul k l i := by
    change i*c.label (k*l) = i*c.label k*c.label l
    rw [map_mul, mul_assoc]
  fiber_mul := c.fiber_mul

end CosetData
end DependentRotations.Mixing
