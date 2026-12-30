module
public import CommutingLifts.PrismArcsOpposite

/-!
# Annihilators of the exchanged endpoint and the third reduction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

theorem ker_u (a : p.Step) :
    p.up.u * a = 0 ↔ p.y * (a.f - (p.x + p.d) * a.g) = 0 ∧ p.u * a.h = 0 := by
  rw [up_u]
  constructor
  · intro h
    exact ⟨by simpa using congrArg Step.g h,congrArg Step.h h⟩
  · rintro ⟨h,e⟩
    have hh := p.killRight h
    ext <;> simp [h,e]
    linear_combination hh + a.g * p.xa

theorem ker_v (a : p.Step) :
    p.up.v * a = 0 ↔ p.x * (a.f - (p.y - p.d) * a.h) = 0 ∧ p.v * a.g = 0 := by
  rw [up_v]
  constructor
  · intro h
    exact ⟨by simpa using congrArg Step.h h,congrArg Step.g h⟩
  · rintro ⟨h,e⟩
    have hh := p.killLeft h
    ext <;> simp [h,e]
    linear_combination hh + a.h * p.yb

theorem ker_w (a : p.Step) :
    p.up.w * a = 0 ↔ p.u * p.collapse a = 0 ∧ p.v * p.collapse a = 0 := by
  rw [up_w]
  constructor
  · intro h
    exact ⟨congrArg Step.h h,by simpa using congrArg Step.g h⟩
  · rintro ⟨h,e⟩
    ext <;> simp [h,e,p.vanishes_w e]

variable (S : Type*) [CommRing S] [Algebra S R]

theorem exchange_hi (z : R) (hz : z ∈ (p.K S).hi) : p.inc z ∈ (p.up.D S).hi := by
  rwa [D_hi,ker_w,collapse_inc,← K_hi p S]

theorem exchange_lo (z : R) :
    p.inc z ∈ (p.up.D S).lo ↔ z ∈ (p.K S).lo := by
  rw [D_lo,K_lo]
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    rw [ker_u] at ha
    rw [ker_v] at hb
    have hf := congrArg Step.f e
    have hg := congrArg Step.g e
    have hh := congrArg Step.h e
    simp only [Step.add_f, Step.add_g, Step.add_h, inc_f, inc_g, inc_h] at hf hg hh
    refine ⟨_,_,-a.h,-b.g,hb.1,ha.1,by simp [ha.2],by simp [hb.2],?_⟩
    linear_combination hf - (p.x + p.d) * hg - (p.y - p.d) * hh
  · rintro ⟨i,j,g,h,hi,hj,hg,hh,rfl⟩
    refine ⟨⟨j + (p.x + p.d) * h,h,-g⟩,⟨i + (p.y - p.d) * g,-h,g⟩,?_,?_,?_⟩
    · simp [ker_u,hj,hg]
    · simp [ker_v,hi,hh]
    · ext <;> simp [-map_add,-map_mul]
      ring

theorem exchange_onto (z : p.Step) (hz : z ∈ (p.up.D S).hi) :
    ∃ a ∈ (p.K S).hi, p.inc a - z ∈ (p.up.D S).lo := by
  rw [D_hi,ker_w] at hz
  refine ⟨p.collapse z,hz,?_⟩
  rw [D_lo]
  refine ⟨⟨(p.x + p.d) * (-z.g),-z.g,0⟩,⟨(p.y - p.d) * (-z.h),0,-z.h⟩,?_,?_,?_⟩
  · simp [ker_u]
  · simp [ker_v]
  · ext <;> simp
    unfold collapse
    ring

def exchange : (p.K S).Space ≃ₗ[S] (p.up.D S).Space :=
  (p.K S).equiv _ (p.includeStep S) (p.exchange_hi S)
    (fun a _ => p.exchange_lo S a) (p.exchange_onto S)

end Board

end PrismArcs

end
end CommutingLifts
