module
public import CommutingLifts.PrismArcsCross

/-!
# Eliminating the switched intersection without any reflexivity assumption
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

def oppositeLift : R →ₗ[S] p.Step where
  toFun z := ⟨0,0,p.u * z⟩
  map_add' := by intros; ext <;> simp [mul_add]
  map_smul' := by intros; ext <;> simp

theorem switched_hi (z : R) (hz : z ∈ (p.D S).hi) :
    p.oppositeLift S z ∈ (p.up.L S).hi := by
  rw [D_hi] at hz
  rw [L_hi]
  constructor
  · refine ⟨⟨0,0,z⟩,?_⟩
    rw [up_u]
    simp [oppositeLift]
  · refine ⟨⟨-((p.x + p.A) * z),0,0⟩,?_⟩
    rw [up_v]
    ext <;> simp [oppositeLift,← mul_assoc,other_w,hz,u]

theorem vanishes_w {z} (hz : p.v * z = 0) : p.w * z = 0 := by
  linear_combination z * p.other_w - (p.x + p.A) * hz

@[simp] theorem collapse_inc (z) : p.collapse (p.inc z) = z := by simp [collapse]

theorem switched_lo (z : R) :
    p.oppositeLift S z ∈ (p.up.L S).lo ↔ z ∈ (p.D S).lo := by
  rw [L_lo, D_lo]
  constructor
  · rintro ⟨a,ha⟩
    rw [up_w] at ha
    have hg := congrArg Step.g ha
    have hh := congrArg Step.h ha
    simp only [oppositeLift,LinearMap.coe_mk,AddHom.coe_mk] at hg hh
    exact ⟨z - p.collapse a,p.collapse a,by rw [mul_sub,hh,sub_self],
      by simpa using hg,sub_add_cancel _ _⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    refine ⟨p.inc b,?_⟩
    rw [up_w,collapse_inc]
    simp [oppositeLift,p.vanishes_w hb,hb,mul_add,ha]

theorem switched_onto (z : p.Step) (hz : z ∈ (p.up.L S).hi) :
    ∃ a ∈ (p.D S).hi, p.oppositeLift S a - z ∈ (p.up.L S).lo := by
  obtain ⟨⟨c,hc⟩,⟨b,hb⟩⟩ := (p.up.L_hi S z).mp hz
  have hx : (p.up.x + p.up.d) * z = 0 := by rw [← hc, ← mul_assoc, xa, zero_mul]
  have hy : (p.up.y - p.up.d) * z = 0 := by rw [← hb, ← mul_assoc, yb, zero_mul]
  rw [up_cross] at hx
  rw [up_reverse] at hy
  rw [up_u] at hc
  rw [up_v] at hb
  have zg := congrArg Step.g hb
  have zh := congrArg Step.h hc
  have xf := congrArg Step.g hx
  have yf := congrArg Step.h hy
  dsimp only [Step.zero_g,Step.zero_h] at zg zh xf yf
  rw [← zg,← mul_assoc,uvV] at xf
  rw [← zh,← mul_assoc,uvU] at yf
  refine ⟨b.g + c.h,?_,?_⟩
  · rw [D_hi]
    linear_combination xf - yf
  · rw [L_lo]
    refine ⟨p.inc b.g,?_⟩
    rw [up_w,collapse_inc]
    ext <;> simp [oppositeLift,zg,zh,mul_add]
    linear_combination xf

def opposite : (p.D S).Space ≃ₗ[S] (p.up.L S).Space :=
  (p.D S).equiv _ (p.oppositeLift S) (p.switched_hi S)
    (fun a _ => p.switched_lo S a) (p.switched_onto S)

end Board

end PrismArcs

end
end CommutingLifts
