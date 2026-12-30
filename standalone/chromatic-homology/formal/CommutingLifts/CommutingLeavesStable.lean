module
public import CommutingLifts.CommutingLeavesSequences

/-!
# Dimension shifting without dividing a group order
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

namespace SES
variable (a : SES A B C) (b : SES D E F) [Fintype G]

theorem extend_diagram (hb : E.Weak) {f : Lin A D} (hf : Inter f) :
    ∃ (u : Lin B E) (v : Lin C F), Inter u ∧ Inter v ∧
      (∀ x, u (a.i x) = b.i (f x)) ∧ (∀ x, v (a.q x) = b.q (u x)) := by
  obtain ⟨u,hu,he⟩ := a.extend_to_middle b hb hf
  have hi : ∀ x, u (a.i x) = b.i (f x) := fun x => LinearMap.congr_fun he x
  have hz : ∀ x, (b.q.comp u) (a.i x) = 0 := by
    intro x
    rw [LinearMap.comp_apply, hi, b.qi]
  exact ⟨u, (b.q.comp u).comp a.s, hu, a.through_inter (b.hq.comp hu) hz,
    hi, a.through _ hz⟩

/-- If the left vertical arrow is a trace, the right one factors through
the lower middle object modulo a lift through the lower kernel. -/
theorem diagram_null (hb : E.Weak)
    {f : Lin A D} {u : Lin B E} {v : Lin C F} (hu : Inter u)
    (hi : ∀ x, u (a.i x) = b.i (f x)) (hq : ∀ x, v (a.q x) = b.q (u x))
    (hf : Null f) : Null v := by
  obtain ⟨t,rfl⟩ := hf
  let d := tr (t.comp a.r)
  have hd : d.comp a.i = tr t := by
    rw [show d = _ from (rfl : d = tr (t.comp a.r)), ← tr_pre _ a.hi, LinearMap.comp_assoc,
      show a.r.comp a.i = LinearMap.id from LinearMap.ext a.ri, LinearMap.comp_id]
  let w := u - b.i.comp d
  have hw : Inter w := hu.sub (b.hi.comp (tr_inter _))
  have hz : ∀ x, w (a.i x) = 0 := by
    intro x
    have p : d (a.i x) = tr t x := LinearMap.congr_fun hd x
    simp [w,hi,p]
  have hv : b.q.comp (w.comp a.s) = v := by
    ext y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, a.through _ hz, hq]
    simp [w,b.qi]
  rw [← hv]
  exact null_factor hb (a.through_inter hw hz) b.hq

include a in
theorem diagram_identity (hb : B.Weak)
    {f : Lin A A} {u : Lin B B} {v : Lin C C} (hu : Inter u)
    (hi : ∀ x, u (a.i x) = a.i (f x)) (hq : ∀ x, v (a.q x) = a.q (u x))
    (hf : Null (f - LinearMap.id)) : Null (v - LinearMap.id) := by
  refine a.diagram_null a hb (hu.sub (inter_id B)) ?_ ?_ hf
  · intro x
    simp [hi]
  · intro x
    simp [hq]

include a b in
theorem shift (hB : B.Weak) (hE : E.Weak) (h : Stable A D) : Stable C F := by
  obtain ⟨f,g,hf,hg,hl,hr⟩ := h
  obtain ⟨u,v,hu,hv,hi,hq⟩ := a.extend_diagram b hE hf
  obtain ⟨u',v',hu',hv',hi',hq'⟩ := b.extend_diagram a hB hg
  refine ⟨v,v',hv,hv',?_,?_⟩
  · exact a.diagram_identity hB (hu'.comp hu)
      (fun x => by simp [hi,hi']) (fun x => by simp [hq,hq']) hl
  · exact b.diagram_identity hE (hu.comp hu')
      (fun x => by simp [hi,hi']) (fun x => by simp [hq,hq']) hr

end SES

end Lattice

end CommutingLeaves

end
end CommutingLifts
