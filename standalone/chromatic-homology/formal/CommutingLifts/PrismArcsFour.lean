module
public import CommutingLifts.PrismArcsProject

/-!
# The four-step isomorphism over an arbitrary ground algebra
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

theorem center_hi (z : R) (hz : z ∈ (p.W S).hi) : p.inc z ∈ (p.up.K S).hi := by
  obtain ⟨hx,hy⟩ := (p.W_hi S z).mp hz
  simp [K_hi,ker_u,ker_v,hx,hy]

theorem center_lo (z : R) :
    p.inc z ∈ (p.up.K S).lo ↔ z ∈ (p.W S).lo := by
  constructor
  · intro hz
    simpa [retractStep] using p.project_rel S (p.inc z) hz
  · rw [K_lo,W_lo]
    rintro ⟨i,j,hi,hj,rfl⟩
    refine ⟨⟨p.U * i,i,-j⟩,⟨p.V * j,-i,j⟩,0,0,?_,?_,by simp,by simp,?_⟩
    · rw [ker_X]
      exact ⟨rfl,by unfold v; linear_combination (p.y + p.B) * hi,by simp [hj]⟩
    · rw [ker_Y]
      exact ⟨rfl,by unfold u; linear_combination (p.x + p.A) * hj,by simp [hi]⟩
    · ext <;> simp [-map_add,-map_mul]
      unfold U V
      linear_combination hi + hj

theorem center_onto (a : p.Step) (ha : a ∈ (p.up.K S).hi) :
    ∃ z ∈ (p.W S).hi, p.inc z - a ∈ (p.up.K S).lo := by
  rw [K_hi,ker_u,ker_v] at ha
  obtain ⟨⟨hy,hu⟩,⟨hx,hv⟩⟩ := ha
  refine ⟨p.retractStep a,?_,?_⟩
  · rw [W_hi]
    have ex := p.xv
    have ey := p.yu
    unfold retractStep
    unfold U V d u v at *
    constructor
    · linear_combination hx - a.g * ex + hv - hu
    · linear_combination hy - a.h * ey + hu - hv
  · rw [K_lo]
    refine ⟨⟨p.U * (-a.g),-a.g,0⟩,⟨p.V * (-a.h),0,-a.h⟩,0,0,?_,?_,
      by simp,by simp,?_⟩
    · rw [ker_X]
      simp [hv]
    · rw [ker_Y]
      simp [hu]
    · ext <;> simp
      unfold retractStep
      ring

def center : (p.W S).Space ≃ₗ[S] (p.up.K S).Space :=
  (p.W S).equiv _ (p.includeStep S) (p.center_hi S)
    (fun a _ => p.center_lo S a) (p.center_onto S)

/-- A four-step return. The only map of positive degree is the opposite lift,
which sends z to t · u · z and has degree three. -/
def four : (p.W S).Space ≃ₗ[S] (p.up.up.up.up.T S).Space :=
  (p.center S).trans ((p.up.exchange S).trans
    ((p.up.up.opposite S).trans (p.up.up.up.cross S)))

end Board

end PrismArcs

end
end CommutingLifts
