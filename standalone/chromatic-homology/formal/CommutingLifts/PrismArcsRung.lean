module
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Ordered endpoint equations and the three-branch step ring over an arbitrary commutative ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

/-- The three endpoint identities, before separating or specializing any roots. -/
structure Board (R : Type*) [CommRing R] where
  A : R
  B : R
  x : R
  y : R
  quad : x * (x + A) + y * (y + B) + x * y = 0
  left : (x + (A - B)) * (x * (x + A)) = 0
  right : (y - (A - B)) * (y * (y + B)) = 0

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

def d := p.A - p.B
def U := p.x + p.y + p.A
def V := p.x + p.y + p.B
def u := p.x * (p.x + p.A)
def v := p.y * (p.y + p.B)
def w := p.u * (p.y + p.B)

theorem yu : p.y * p.V = -p.u := by
  unfold u V
  linear_combination p.quad

theorem xv : p.x * p.U = -p.v := by
  unfold v U
  linear_combination p.quad

theorem xa : (p.x + p.d) * p.u = 0 := p.left
theorem yb : (p.y - p.d) * p.v = 0 := p.right

theorem other_w : p.v * (p.x + p.A) = -p.w := by
  unfold w v u
  linear_combination (p.y + p.B) * p.quad - p.right

theorem tangent : (p.x + p.A) * (p.x + p.d) + p.U * (p.y - p.d) = 0 := by
  unfold d U
  linear_combination p.quad

/-- An element of the extension written in the basis 1, s, t. -/
@[ext] structure Step (p : Board R) where
  f : R
  g : R
  h : R

namespace Step

variable {p}

instance : Zero p.Step := ⟨⟨0, 0, 0⟩⟩
instance : One p.Step := ⟨⟨1, 0, 0⟩⟩
instance : Add p.Step := ⟨fun a b => ⟨a.f + b.f, a.g + b.g, a.h + b.h⟩⟩
instance : Neg p.Step := ⟨fun a => ⟨-a.f, -a.g, -a.h⟩⟩
instance : Mul p.Step := ⟨fun a b =>
  ⟨a.f * b.f, a.f * b.g + a.g * b.f - (p.x + p.U) * a.g * b.g,
    a.f * b.h + a.h * b.f - (p.y + p.V) * a.h * b.h⟩⟩

@[simp] theorem zero_f : (0 : p.Step).f = 0 := rfl
@[simp] theorem zero_g : (0 : p.Step).g = 0 := rfl
@[simp] theorem zero_h : (0 : p.Step).h = 0 := rfl
@[simp] theorem one_f : (1 : p.Step).f = 1 := rfl
@[simp] theorem one_g : (1 : p.Step).g = 0 := rfl
@[simp] theorem one_h : (1 : p.Step).h = 0 := rfl
@[simp] theorem add_f (a b : p.Step) : (a + b).f = a.f + b.f := rfl
@[simp] theorem add_g (a b : p.Step) : (a + b).g = a.g + b.g := rfl
@[simp] theorem add_h (a b : p.Step) : (a + b).h = a.h + b.h := rfl
@[simp] theorem neg_f (a : p.Step) : (-a).f = -a.f := rfl
@[simp] theorem neg_g (a : p.Step) : (-a).g = -a.g := rfl
@[simp] theorem neg_h (a : p.Step) : (-a).h = -a.h := rfl
theorem mul_f (a b : p.Step) : (a * b).f = a.f * b.f := rfl
theorem mul_g (a b : p.Step) :
    (a * b).g = a.f * b.g + a.g * b.f - (p.x + p.U) * a.g * b.g := rfl
theorem mul_h (a b : p.Step) :
    (a * b).h = a.f * b.h + a.h * b.f - (p.y + p.V) * a.h * b.h := rfl

instance : CommRing p.Step where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp [add_assoc]
  add_comm := by intros; ext <;> simp [add_comm]
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  mul_comm := by intros; ext <;> simp only [mul_f, mul_g, mul_h] <;> ring
  mul_assoc := by intros; ext <;> simp only [mul_f, mul_g, mul_h] <;> ring
  one_mul := by intros; ext <;> simp [mul_f, mul_g, mul_h]
  mul_one := by intros; ext <;> simp [mul_f, mul_g, mul_h]
  zero_mul := by intros; ext <;> simp [mul_f, mul_g, mul_h]
  mul_zero := by intros; ext <;> simp [mul_f, mul_g, mul_h]
  left_distrib := by intros; ext <;> simp [mul_f, mul_g, mul_h] <;> ring
  right_distrib := by intros; ext <;> simp [mul_f, mul_g, mul_h] <;> ring

@[simp] theorem sub_f (a b : p.Step) : (a - b).f = a.f - b.f := by simp [sub_eq_add_neg]
@[simp] theorem sub_g (a b : p.Step) : (a - b).g = a.g - b.g := by simp [sub_eq_add_neg]
@[simp] theorem sub_h (a b : p.Step) : (a - b).h = a.h - b.h := by simp [sub_eq_add_neg]

end Step

def inc : R →+* p.Step where
  toFun z := ⟨z,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp [Step.mul_f, Step.mul_g, Step.mul_h]

@[simp] theorem inc_f (z) : (p.inc z).f = z := rfl
@[simp] theorem inc_g (z) : (p.inc z).g = 0 := rfl
@[simp] theorem inc_h (z) : (p.inc z).h = 0 := rfl

theorem inc_mul (z) (a : p.Step) :
    p.inc z * a = ⟨z * a.f,z * a.g,z * a.h⟩ := by
  ext <;> simp [Step.mul_f, Step.mul_g, Step.mul_h]

instance (S : Type*) [CommRing S] [Algebra S R] : Algebra S p.Step :=
  (p.inc.comp (algebraMap S R)).toAlgebra

theorem ground (S : Type*) [CommRing S] [Algebra S R] (z : S) :
    algebraMap S p.Step z = p.inc (algebraMap S R z) := rfl

@[simp] theorem step_smul {S : Type*} [CommRing S] [Algebra S R] (z : S) (a : p.Step) :
    z • a = ⟨z • a.f,z • a.g,z • a.h⟩ := by
  simp only [Algebra.smul_def, p.ground, p.inc_mul]


end Board

end PrismArcs

end
end CommutingLifts
