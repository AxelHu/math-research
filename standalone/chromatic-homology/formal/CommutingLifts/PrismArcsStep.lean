module
public import CommutingLifts.PrismArcsRung

/-!
# Endpoint multiplication on all three summands and the switched endpoint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

def X : p.Step := ⟨p.x,1,0⟩
def Y : p.Step := ⟨p.y,0,1⟩

theorem mulX (a : p.Step) :
    p.X * a = ⟨p.x * a.f, a.f - p.U * a.g, p.x * a.h⟩ := by
  ext <;> simp [X, Step.mul_f, Step.mul_g, Step.mul_h]
  ring

theorem mulY (a : p.Step) :
    p.Y * a = ⟨p.y * a.f, p.y * a.g, a.f - p.V * a.h⟩ := by
  ext <;> simp [Y, Step.mul_f, Step.mul_g, Step.mul_h]
  ring

theorem Xquad : p.X * (p.X + p.inc p.A) = ⟨p.u,-p.y,0⟩ := by
  rw [mulX]
  ext <;> simp [X, u, U]

theorem Yquad : p.Y * (p.Y + p.inc p.B) = ⟨p.v,0,-p.x⟩ := by
  rw [mulY]
  ext <;> simp [Y, v, V]

def up : Board p.Step where
  A := p.inc p.A
  B := p.inc p.B
  x := p.X
  y := p.Y
  quad := by
    rw [Xquad, Yquad, mulX]
    ext <;> simp [Y]
    exact p.quad
  left := by
    rw [Xquad, ← map_sub, add_mul, mulX, inc_mul]
    ext <;> simp
    · simpa [add_mul, d] using p.xa
    · unfold U u
      linear_combination p.quad
  right := by
    rw [Yquad, ← map_sub, sub_mul, mulY, inc_mul]
    ext <;> simp
    · simpa [sub_mul, d] using p.yb
    · unfold V v
      linear_combination p.quad

@[simp] theorem up_A : p.up.A = p.inc p.A := rfl
@[simp] theorem up_B : p.up.B = p.inc p.B := rfl
@[simp] theorem up_d : p.up.d = p.inc p.d := (map_sub p.inc p.A p.B).symm
@[simp] theorem up_x (a : p.Step) :
    p.up.x * a = ⟨p.x * a.f, a.f - p.U * a.g, p.x * a.h⟩ := p.mulX a
@[simp] theorem up_y (a : p.Step) :
    p.up.y * a = ⟨p.y * a.f, p.y * a.g, a.f - p.V * a.h⟩ := p.mulY a

theorem up_u (a : p.Step) :
    p.up.u * a = ⟨p.u * a.f, -p.y * (a.f - (p.x + p.d) * a.g), p.u * a.h⟩ := by
  unfold u
  rw [mul_assoc, add_mul, up_x, up_A, inc_mul, up_x]
  ext <;> simp only [Step.add_f, Step.add_g, Step.add_h]
  · ring
  · unfold U d
    linear_combination a.g * p.quad
  · ring

theorem up_v (a : p.Step) :
    p.up.v * a = ⟨p.v * a.f, p.v * a.g, -p.x * (a.f - (p.y - p.d) * a.h)⟩ := by
  unfold v
  rw [mul_assoc, add_mul, up_y, up_B, inc_mul, up_y]
  ext <;> simp only [Step.add_f, Step.add_g, Step.add_h]
  · ring
  · ring
  · unfold V d
    linear_combination a.h * p.quad

/-- The evaluation of the last step at the interchanged endpoint. -/
def collapse (a : p.Step) : R := a.f - (p.x + p.d) * a.g - (p.y - p.d) * a.h

theorem up_w (a : p.Step) :
    p.up.w * a = ⟨p.w * p.collapse a, -p.v * p.collapse a, p.u * p.collapse a⟩ := by
  unfold w
  rw [mul_assoc, add_mul, up_y, up_B, inc_mul, up_u]
  ext <;> simp only [collapse, Step.add_f, Step.add_g, Step.add_h]
  · have hv := p.yb
    have hw := p.other_w
    unfold w at hw
    linear_combination a.g * (p.y + p.B) * p.xa +
      a.h * (p.y - p.d) * hw - a.h * (p.x + p.A) * hv
  · have hv := p.yb
    unfold v at *
    linear_combination -a.h * hv
  · unfold V d
    unfold u
    linear_combination (a.g - a.h) * p.left

theorem up_cross (a : p.Step) :
    (p.up.x + p.up.d) * a =
      ⟨(p.x+p.d) * a.f, a.f - p.V * a.g,(p.x+p.d) * a.h⟩ := by
  rw [add_mul, up_x, up_d, inc_mul]
  ext <;> simp [d, U, V] <;> ring

theorem up_reverse (a : p.Step) :
    (p.up.y - p.up.d) * a =
      ⟨(p.y-p.d) * a.f,(p.y-p.d) * a.g,a.f - p.U * a.h⟩ := by
  rw [sub_mul, up_y, up_d, inc_mul]
  ext <;> simp [d, U, V] <;> ring

end Board

end PrismArcs

end
end CommutingLifts
