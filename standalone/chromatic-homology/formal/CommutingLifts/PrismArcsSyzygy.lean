module
public import CommutingLifts.PrismArcsCentral

/-!
# Vanishing of the obstruction and the exact representatives in the middle of the sequence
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

/-- A central representative one step later suffices to eliminate the
potential contribution from negative homology. -/
theorem negative_zero (sur : Function.Surjective (p.up.centralMap S))
    (g h : R) (hgh : p.diff false (g,h) = 0) :
    p.x * g ∈ (p.T S).lo := by
  let t : (p.homology false S).hi := ⟨(g,h),hgh⟩
  obtain ⟨z,hz⟩ := sur ((p.period true S).symm ((p.homology false S).cls t))
  obtain ⟨a,rfl⟩ := (p.up.W S).onto z
  have he := congrArg (p.period true S) hz
  rw [centralMap_cls,period_apply,LinearEquiv.apply_symm_apply] at he
  have ha : p.x * a.val.h = 0 := ((p.ker_X a).mp a.property.1).2.2
  have hb := ((p.homology false S).same t _).mp he.symm
  change (g,h) - p.reducePair true S (a.val,0) ∈ (p.homology false S).lo at hb
  rw [reduce_center,hom_lo] at hb
  obtain ⟨⟨b,c⟩,hbc⟩ := hb
  have hx := congrArg Prod.fst hbc
  simp only [Bool.not_false,diff,Prod.fst_sub] at hx
  rw [T_lo]
  use b+c,b
  unfold u v
  linear_combination p.x * hx + b * p.quad - ha

theorem syzygy_center (g h : R) (e : p.x * g + p.y * h = 0) :
    p.V * g - (p.x + p.A) * h ∈ (p.W S).hi := by
  rw [W_hi]
  have hu := p.yu
  unfold u at hu
  constructor
  · linear_combination p.V * e - h * hu
  · linear_combination g * hu - (p.x + p.A) * e

theorem syzygy_lo (g h : R) (e : p.x * g + p.y * h = 0)
    (hz : p.x * g ∈ (p.T S).lo) :
    p.V * g - (p.x + p.A) * h ∈ (p.W S).lo := by
  obtain ⟨a,b,hb⟩ := (p.T_lo S _).mp hz
  let l := g - (p.x + p.A) * a + p.U * b
  let k := h - p.V * a + (p.y + p.B) * b
  have hl : p.x * l = 0 := by
    unfold l
    have hx := p.xv
    unfold u at hb
    linear_combination b * hx - hb
  have hk : p.y * k = 0 := by
    unfold k
    have hy := p.yu
    unfold v at hb
    linear_combination e + hb - a * hy
  rw [W_lo]
  refine ⟨-k,l,by rw [mul_neg,hk,neg_zero],hl,?_⟩
  have hq : p.V * p.U - (p.x + p.A) * (p.y + p.B) = 0 := by
    unfold U V
    linear_combination p.quad
  have eq : p.y + p.B = p.V - p.x := by unfold V; ring
  rw [eq]
  have eq' : p.V * l - (p.x + p.A) * k = p.V * g - (p.x + p.A) * h := by
    unfold l k
    linear_combination b * hq
  linear_combination eq' - hl

theorem syzygy_injective (sur : Function.Surjective (p.up.centralMap S))
    (g h : R) (e : p.x * g + p.y * h = 0)
    (hz : p.V * g - (p.x + p.A) * h ∈ (p.W S).lo) :
    p.x * g ∈ (p.T S).lo := by
  obtain ⟨a,b,ha,hb,he⟩ := (p.W_lo S _).mp hz
  have huv : p.V * b = (p.y + p.B) * b := by unfold V; linear_combination hb
  have hj : p.diff false (g-b,h+a) = 0 := by
    ext <;> simp only [diff, Prod.fst_zero,Prod.snd_zero]
    · linear_combination -he - huv
    · linear_combination -e + hb - ha
  simpa only [mul_sub,hb,sub_zero] using p.negative_zero S sur (g-b) (h+a) hj

end Board

end PrismArcs

end
end CommutingLifts
