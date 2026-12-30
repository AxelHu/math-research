module
public import CommutingLifts.PrismArcsModel

/-!
# Divisibility tests and the one-endpoint quotients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

namespace Board

variable {R : Type*} [CommRing R] (p : Board R)

theorem dvd_X (z : p.Step) :
    p.up.x ∣ z ↔ p.v ∣ (z.f - p.x * z.g) ∧ p.x ∣ z.h := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [up_x]
    refine ⟨⟨-a.g,?_⟩,⟨a.h,rfl⟩⟩
    dsimp only
    linear_combination a.g * p.xv
  · rintro ⟨⟨g,hg⟩,⟨h,hh⟩⟩
    use ⟨z.g - p.U * g,-g,h⟩
    rw [up_x]
    ext <;> dsimp only
    · linear_combination hg + g * p.xv
    · ring
    · exact hh

theorem dvd_Y (z : p.Step) :
    p.up.y ∣ z ↔ p.u ∣ (z.f - p.y * z.h) ∧ p.y ∣ z.g := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [up_y]
    refine ⟨⟨-a.h,?_⟩,⟨a.g,rfl⟩⟩
    dsimp only
    linear_combination a.h * p.yu
  · rintro ⟨⟨h,hh⟩,⟨g,hg⟩⟩
    use ⟨z.h - p.V * h,g,-h⟩
    rw [up_y]
    ext <;> dsimp only
    · linear_combination hh + h * p.yu
    · exact hg
    · ring

theorem dvd_u (z : p.Step) :
    p.up.u ∣ z ↔ z.f = p.V * z.g ∧ p.y ∣ z.g ∧ p.u ∣ z.h := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [up_u]
    refine ⟨?_,⟨-(a.f - (p.x + p.d) * a.g),by dsimp only; ring⟩,⟨a.h,rfl⟩⟩
    dsimp only
    linear_combination (a.f - (p.x + p.d) * a.g) * p.yu + a.g * p.xa
  · rintro ⟨e,⟨g,hg⟩,⟨h,hh⟩⟩
    use ⟨-g,0,h⟩
    rw [up_u]
    ext <;> dsimp only
    · rw [e,hg,← mul_assoc,mul_comm p.V,p.yu]
      ring
    · simp [hg]
    · exact hh

theorem dvd_v (z : p.Step) :
    p.up.v ∣ z ↔ z.f = p.U * z.h ∧ p.x ∣ z.h ∧ p.v ∣ z.g := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [up_v]
    refine ⟨?_,⟨-(a.f - (p.y - p.d) * a.h),by dsimp only; ring⟩,⟨a.g,rfl⟩⟩
    dsimp only
    linear_combination (a.f - (p.y - p.d) * a.h) * p.xv + a.h * p.yb
  · rintro ⟨e,⟨h,hh⟩,⟨g,hg⟩⟩
    use ⟨-h,g,0⟩
    rw [up_v]
    ext <;> dsimp only
    · rw [e,hh,← mul_assoc,mul_comm p.U,p.xv]
      ring
    · exact hg
    · simp [hh]

theorem T_dvd (S : Type*) [CommRing S] [Algebra S R] (z) :
    z ∈ (p.T S).hi ↔ p.x ∣ z ∧ p.y ∣ z := by
  rw [T_hi]
  simp only [dvd_def,eq_comm]

theorem T_le (S : Type*) [CommRing S] [Algebra S R] : (p.T S).lo ≤ (p.T S).hi := by
  intro z hz
  obtain ⟨g,h,rfl⟩ := (p.T_lo S z).mp hz
  rw [T_dvd]
  refine ⟨⟨(p.x + p.A) * g - p.U * h,?_⟩,⟨(p.y + p.B) * h - p.V * g,?_⟩⟩
  · unfold u
    linear_combination h * p.xv
  · unfold v
    linear_combination g * p.yu

end Board

end PrismArcs

end
end CommutingLifts
