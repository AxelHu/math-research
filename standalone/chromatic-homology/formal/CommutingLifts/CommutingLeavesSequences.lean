module
public import CommutingLifts.CommutingLeavesNorm

/-!
# Comparison diagrams for linearly split exact sequences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

/-- Split over the base ring. Equivariance is required only of i and q. -/
structure SES (A B C : Lattice R G) where
  i : Lin A B
  q : Lin B C
  r : Lin B A
  s : Lin C B
  hi : Inter i
  hq : Inter q
  ri (x) : r (i x) = x
  qi (x) : q (i x) = 0
  qs (x) : q (s x) = x
  parts (x) : i (r x) + s (q x) = x

namespace SES

variable (a : SES A B C) (b : SES D E F)

theorem injective : Function.Injective a.i := Function.LeftInverse.injective a.ri

theorem surjective : Function.Surjective a.q := Function.RightInverse.surjective a.qs

theorem in_image (x : B.V) (h : a.q x = 0) : a.i (a.r x) = x := by
  simpa only [h, map_zero, add_zero] using a.parts x

theorem through (f : Lin B D) (hf : ∀ x, f (a.i x) = 0) (y : B.V) :
    f (a.s (a.q y)) = f y := by
  have h := congrArg f (a.parts y)
  rwa [map_add, hf, zero_add] at h

theorem through_inter {f : Lin B D} (hf : Inter f) (h : ∀ x, f (a.i x) = 0) :
    Inter (f.comp a.s) := by
  intro g x
  obtain ⟨y,rfl⟩ := a.surjective x
  rw [LinearMap.comp_apply, ← a.hq, a.through f h, hf, LinearMap.comp_apply, a.through f h]

theorem cancel_epi {u v : Lin C D} (h : u.comp a.q = v.comp a.q) : u = v := by
  ext x
  obtain ⟨y,rfl⟩ := a.surjective x
  exact LinearMap.congr_fun h y

variable [Fintype G]

theorem extend_to_middle (he : E.Weak) {f : Lin A D} (hf : Inter f) :
    ∃ u : Lin B E, Inter u ∧ u.comp a.i = b.i.comp f := by
  obtain ⟨w,hw⟩ := he
  refine ⟨tr ((w.comp (b.i.comp f)).comp a.r), tr_inter _, ?_⟩
  rw [← tr_pre _ a.hi, LinearMap.comp_assoc, show a.r.comp a.i = LinearMap.id from
      LinearMap.ext a.ri, LinearMap.comp_id, tr_pre w (b.hi.comp hf), hw, LinearMap.id_comp]

theorem retract (ha : A.Weak) :
    ∃ r : Lin B A, Inter r ∧ r.comp a.i = LinearMap.id := by
  obtain ⟨t,ht⟩ := ha
  refine ⟨tr (t.comp a.r), tr_inter _, ?_⟩
  rw [← tr_pre _ a.hi, LinearMap.comp_assoc, show a.r.comp a.i = LinearMap.id from
      LinearMap.ext a.ri, LinearMap.comp_id, ht]

include a

theorem stable_target (ha : A.Weak) : Stable C B := by
  obtain ⟨r,hr,he⟩ := a.retract ha
  let u := LinearMap.id - a.i.comp r
  have hu : Inter u := (inter_id B).sub (a.hi.comp hr)
  have h0 : ∀ x, u (a.i x) = 0 := by
    intro x
    have p : r (a.i x) = x := LinearMap.congr_fun he x
    simp [u, p]
  refine ⟨u.comp a.s, a.q, a.through_inter hu h0, a.hq, ?_, ?_⟩
  · rw [show a.q.comp (u.comp a.s) = LinearMap.id by
      ext x; simp [u, a.qi, a.qs], sub_self]
    exact null_zero _ _
  · rw [show (u.comp a.s).comp a.q = u from LinearMap.ext (a.through u h0)]
    change Null (LinearMap.id - a.i.comp r - LinearMap.id)
    rw [sub_right_comm, sub_self, zero_sub]
    exact (null_factor ha hr a.hi).neg

end SES

variable [Fintype G]

theorem Stable.weak (h : Stable A B) (hb : B.Weak) : A.Weak := by
  obtain ⟨f,g,hf,hg,he,_⟩ := h
  have q := (null_factor hb hf hg).sub he
  rw [sub_sub_cancel] at q
  exact q

theorem SES.weak_target (a : SES A B C) (ha : A.Weak) (hb : B.Weak) : C.Weak :=
  (a.stable_target ha).weak hb

end Lattice

end CommutingLeaves

end
end CommutingLifts
