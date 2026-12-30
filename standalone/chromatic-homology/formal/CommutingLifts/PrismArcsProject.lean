module
public import CommutingLifts.PrismArcsExchange

/-!
# Projecting the last pair of kernels to the central endpoint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

def retractStep (a : p.Step) := a.f - p.U * a.g - p.V * a.h

theorem retract_add (a b : p.Step) :
    p.retractStep (a + b) = p.retractStep a + p.retractStep b := by
  simp [retractStep]
  ring

theorem ker_X (a : p.Step) :
    p.up.x * a = 0 ↔ a.f = p.U * a.g ∧ p.v * a.g = 0 ∧ p.x * a.h = 0 := by
  rw [up_x]
  constructor
  · intro h
    have he : a.f = p.U * a.g := sub_eq_zero.mp (congrArg Step.g h)
    have hf : p.x * a.f = 0 := congrArg Step.f h
    rw [he,← mul_assoc,xv,neg_mul,neg_eq_zero] at hf
    exact ⟨he,hf,congrArg Step.h h⟩
  · rintro ⟨he,hf,hh⟩
    ext <;> simp [he,hh,← mul_assoc,xv,hf]

theorem ker_Y (a : p.Step) :
    p.up.y * a = 0 ↔ a.f = p.V * a.h ∧ p.u * a.h = 0 ∧ p.y * a.g = 0 := by
  rw [up_y]
  constructor
  · intro h
    have he : a.f = p.V * a.h := sub_eq_zero.mp (congrArg Step.h h)
    have hf : p.y * a.f = 0 := congrArg Step.f h
    rw [he,← mul_assoc,yu,neg_mul,neg_eq_zero] at hf
    exact ⟨he,hf,congrArg Step.g h⟩
  · rintro ⟨he,hf,hg⟩
    ext <;> simp [he,hg,← mul_assoc,yu,hf]

variable (S : Type*) [CommRing S] [Algebra S R]

theorem project_X (a : p.Step) (ha : p.up.x * a = 0) :
    p.retractStep a ∈ (p.W S).lo := by
  obtain ⟨he,_,hh⟩ := (p.ker_X a).mp ha
  rw [W_lo]
  refine ⟨0,-a.h,by simp,by simp [hh],?_⟩
  unfold retractStep V
  rw [he]
  linear_combination hh

theorem project_Y (a : p.Step) (ha : p.up.y * a = 0) :
    p.retractStep a ∈ (p.W S).lo := by
  obtain ⟨he,_,hg⟩ := (p.ker_Y a).mp ha
  rw [W_lo]
  refine ⟨-a.g,0,by simp [hg],by simp,?_⟩
  unfold retractStep U
  rw [he]
  linear_combination hg

theorem project_yu (a : p.Step) (ha : p.up.u * a = 0) :
    p.retractStep ((p.up.y - p.up.d) * a) ∈ (p.W S).lo := by
  obtain ⟨hl,hh⟩ := (p.ker_u a).mp ha
  have hy : p.y * (p.V * a.h) = 0 := by rw [← mul_assoc,yu,neg_mul,hh,neg_zero]
  rw [W_lo,up_reverse]
  refine ⟨p.V * a.h - (a.f - (p.x + p.d) * a.g),0,by rw [mul_sub,hy,hl,sub_zero],
    by simp,?_⟩
  have ht := p.tangent
  unfold retractStep
  dsimp only
  unfold U V d at *
  linear_combination a.g * ht - hy

theorem project_xv (a : p.Step) (ha : p.up.v * a = 0) :
    p.retractStep ((p.up.x + p.up.d) * a) ∈ (p.W S).lo := by
  obtain ⟨hl,hg⟩ := (p.ker_v a).mp ha
  have hx : p.x * (p.U * a.g) = 0 := by rw [← mul_assoc,xv,neg_mul,hg,neg_zero]
  rw [W_lo,up_cross]
  refine ⟨0,p.U * a.g - (a.f - (p.y - p.d) * a.h),by simp,
    by rw [mul_sub,hx,hl,sub_zero],?_⟩
  have ht := p.tangent
  unfold retractStep
  dsimp only
  unfold U V d at *
  linear_combination a.h * ht - hx

theorem project_rel (a : p.Step) (ha : a ∈ (p.up.K S).lo) :
    p.retractStep a ∈ (p.W S).lo := by
  obtain ⟨i,j,g,h,hi,hj,hg,hh,rfl⟩ := (p.up.K_lo S a).mp ha
  rw [retract_add,retract_add,retract_add]
  apply Submodule.add_mem
  · exact Submodule.add_mem _ (p.project_X S i hi) (p.project_Y S j hj)
  · exact Submodule.add_mem _ (p.project_yu S g hg) (p.project_xv S h hh)

end Board

end PrismArcs

end
end CommutingLifts
