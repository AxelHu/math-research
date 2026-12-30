module
public import CommutingLifts.PrismArcsDefects

/-!
# The first reduction: constants identify the opposite overlap with the returning defect
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

variable (S : Type*) [CommRing S] [Algebra S R]

theorem cross_hi (z : R) (hz : z ∈ (p.L S).hi) : p.inc z ∈ (p.up.T S).hi := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := (p.L_hi S z).mp hz
  rw [T_hi]
  constructor
  · refine ⟨⟨p.U * (-s),-s,0⟩,?_⟩
    rw [up_x]
    ext <;> simp [← mul_assoc, xv, hs]
  · refine ⟨⟨p.V * (-r),0,-r⟩,?_⟩
    rw [up_y]
    ext <;> simp [← mul_assoc, yu, hr]

theorem cross_lo (z : R) :
    p.inc z ∈ (p.up.T S).lo ↔ z ∈ (p.L S).lo := by
  rw [T_lo, L_lo]
  constructor
  · rintro ⟨a,b,h⟩
    rw [up_u, up_v] at h
    have h0 := congrArg Step.f h
    have h1 := congrArg Step.g h
    have h2 := congrArg Step.h h
    simp only [Step.add_f,Step.add_g,Step.add_h,inc_f,inc_g,inc_h] at h0 h1 h2
    have e1 : p.u * (a.f - (p.x + p.d) * a.g - (p.y + p.B) * b.g) = 0 := by
      apply p.killRight
      unfold v at h1
      linear_combination -h1
    have e2 : p.v * (b.f - (p.y - p.d) * b.h - (p.x + p.A) * a.h) = 0 := by
      apply p.killLeft
      unfold u at h2
      linear_combination -h2
    use b.g - a.h
    have e3 : p.u * (p.y + p.B) = p.w := rfl
    linear_combination h0 - e1 - e2 - a.g * p.xa - b.h * p.yb -
      b.g * e3 - a.h * p.other_w
  · rintro ⟨g,rfl⟩
    refine ⟨p.inc ((p.y + p.B) * g),⟨0,g,0⟩,?_⟩
    rw [up_u, up_v]
    ext <;> simp [w, v,-map_mul,-map_add] <;> ring

theorem cross_onto (z : p.Step) (hz : z ∈ (p.up.T S).hi) :
    ∃ a ∈ (p.L S).hi, p.inc a - z ∈ (p.up.T S).lo := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := (p.up.T_hi S z).mp hz
  rw [up_x] at hb
  rw [up_y] at hc
  have bf := congrArg Step.f hb
  have cf := congrArg Step.f hc
  have bg := congrArg Step.g hb
  have cg := congrArg Step.g hc
  have bh := congrArg Step.h hb
  have ch := congrArg Step.h hc
  dsimp only at bf cf bg cg bh ch
  refine ⟨z.f + p.u * c.g + p.v * b.h,?_,?_⟩
  · rw [L_hi]
    have rel : p.u + p.v + p.x * p.y = 0 := p.quad
    constructor
    · use c.g - c.h - b.h
      linear_combination cf - p.y * (ch - bh) - c.h * p.yu - b.h * rel
    · use b.h - b.g - c.g
      linear_combination bf - p.x * (bg - cg) - b.g * p.xv - c.g * rel
  · rw [T_lo]
    refine ⟨p.inc c.g,p.inc b.h,?_⟩
    rw [up_u,up_v]
    ext <;> simp [cg,bh,-map_mul,-map_add]
    ring

/-- This isomorphism does not need regularity, generic splitting or freeness of the base. -/
def cross : (p.L S).Space ≃ₗ[S] (p.up.T S).Space :=
  (p.L S).equiv _ (p.includeStep S) (p.cross_hi S)
    (fun a _ => p.cross_lo S a) (p.cross_onto S)

end Board

end PrismArcs

end
end CommutingLifts
