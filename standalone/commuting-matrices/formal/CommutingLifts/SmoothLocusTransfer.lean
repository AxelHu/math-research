module

public import CommutingLifts.SmoothLocusEnds

/-!
# Zero end actions factor through one map

For operators A, A' with AX = XA', vanishing of the induced end
actions is equivalent to (A,A') = (XR,RX) for a single R. This
gives the parameter bound of Section 8 without making separate
choices of free blocks of A and A'.
-/

@[expose] public section

namespace CommutingLifts.SmoothLocus
noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

variable (X : Module.End K V)

/-- The two faces of a single homotopy of the two-term complex X. -/
def transfer : E →ₗ[K] (E × E) :=
  (LinearMap.mulLeft K X).prod (LinearMap.mulRight K X)

private theorem inner_inverse : ∃ G : E, X * G * X = X := by
  obtain ⟨s,hs⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  obtain ⟨r,hr⟩ := X.range.subtype.exists_leftInverse_of_injective X.range.ker_subtype
  refine ⟨s.comp r,?_⟩
  apply LinearMap.ext
  intro v
  change X (s (r (X.range.subtype (X.rangeRestrict v)))) = X v
  rw [show r (X.range.subtype (X.rangeRestrict v)) = X.rangeRestrict v from
    LinearMap.congr_fun hr _]
  exact congrArg X.range.subtype (LinearMap.congr_fun hs (X.rangeRestrict v))

variable {X} {A A' : Module.End K V}

theorem transfer_of_zero_ends (h : A * X = X * A')
    (hp : plus X A = 0) (hm : minus X A' = 0) :
    (A,A') ∈ LinearMap.range (transfer X) := by
  obtain ⟨G,hG⟩ := inner_inverse X
  have hA : X * G * A = A := by
    apply LinearMap.ext
    intro v
    have hv : A v ∈ LinearMap.range X := by
      rw [← quotient_zero, ← on_quotient h,hp]
      rfl
    obtain ⟨w,hw⟩ := hv
    rw [mul_apply_eq_comp,← hw,← mul_apply_eq_comp,hG]
  have hA' : A' * G * X = A' := by
    apply LinearMap.ext
    intro v
    have hv : G (X v) - v ∈ LinearMap.ker X := by
      rw [LinearMap.mem_ker,map_sub,← mul_apply_eq_comp,← mul_apply_eq_comp,hG,sub_self]
    have he := on_kernel h ⟨_,hv⟩
    rw [hm,LinearMap.zero_apply,map_zero] at he
    change A' (G (X v)) = A' v
    rw [← sub_eq_zero,← map_sub]
    exact he.symm
  refine ⟨G * A + (A' - G * A * X) * G,?_⟩
  apply Prod.ext
  · change X * (G * A + (A' - G * A * X) * G) = A
    rw [mul_add,← mul_assoc,hA,← mul_assoc,mul_sub,← mul_assoc,← mul_assoc,hA,
      h,sub_self,zero_mul,add_zero]
  · change (G * A + (A' - G * A * X) * G) * X = A'
    rw [add_mul,sub_mul,sub_mul,hA',mul_assoc (G * A) X G,
      mul_assoc (G * A) (X * G) X,hG,add_sub_cancel]

theorem transfer_iff :
    (A,A') ∈ LinearMap.range (transfer X) ↔
      A * X = X * A' ∧ plus X A = 0 ∧ minus X A' = 0 := by
  constructor
  · rintro ⟨R,e⟩
    change (X * R, R * X) = (A,A') at e
    cases Prod.mk.inj e with
    | intro hp hm =>
      rw [← hp,← hm]
      exact ⟨mul_assoc _ _ _,plus_vanish _ _,minus_vanish _ _⟩
  · rintro ⟨h,hp,hm⟩
    exact transfer_of_zero_ends h hp hm

end
end CommutingLifts.SmoothLocus
