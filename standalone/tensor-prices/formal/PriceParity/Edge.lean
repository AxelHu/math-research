module
public import PriceParity.Assemble

@[expose] public section

/-!
# Noncentral blocks of the full comparison

A noncentral block between prepared factors is invertible in both
directions by the cubic dichotomy. There is such a block in every
row, since the frame detects all maps into the radical.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {A B : Type} {a b z v : Code K I} {f : A → Code K I} {g : B → Code K I}

def Slot.Edge (s : Slot a z) (r : Slot b v) (e : z.space ≃ₗ[K] v.space) : Prop :=
  Function.Bijective (mainBlock (s.change r e)) ∧
    Function.Bijective (mainBlock (s.change r e).symm)

variable {e : z.space ≃ₗ[K] v.space} {t : I → v.space}
    (he : cls L z.phase = cls L (affine v.phase e.toLinearMap t))

include he in
theorem Slot.edge_of_crossing (s : Slot a z) (r : Slot b v)
    (ha : NoSplit L a.phase) (hb : Strong L b)
    (hn : ¬ Small L b.phase (mainBlock (s.change r e))) : s.Edge r e := by
  exact blocks_bijective _ (s.compare r e he) ha (hb _) hn

include he in
theorem Slot.cross (s : Slot a z) (p : Frame L v g) (ha : Nonlinear L a)
    (hb : ∀ i, Strong L (g i)) : ∃ i, s.Edge (p.atSlot i) e := by
  by_contra! h
  have ht : Small L v.phase (e.toLinearMap.comp s.ins) := by
    apply p.test (a := a)
    exact fun j => by
      by_contra hn
      exact h j (s.edge_of_crossing he _ ha.1 (hb j) hn)
  have hi : Transfer L a.phase z.phase s.ins s.out := by
    have hf := full_transfer s.e (t := 0) (f := together s.rest.phase a.phase)
      (g := z.phase) (L := L) (by
        apply congrArg (cls L)
        funext w
        rw [s.raw]
        simp [affine])
    rw [show translate z.phase 0 = z.phase by funext w; rw [translate,add_zero]] at hf
    exact (transfer_inr L s.rest.phase a.phase).comp hf
  have hs := (hi.comp (full_transfer e he)).small_other (ht.shift t)
  apply ha.2
  have hu : (s.out.comp e.symm.toLinearMap).comp (e.toLinearMap.comp s.ins) =
      (1 : End K a.space) := by
    apply LinearMap.ext
    intro x
    change s.out (e.symm (e (s.ins x))) = x
    rw [e.symm_apply_apply]
    exact LinearMap.congr_fun s.retract x
  have hsmall := hs.comp (e.toLinearMap.comp s.ins)
  rwa [hu] at hsmall

include he in
theorem Slot.matching (s : Slot a z) (r : Slot b v) (h : s.Edge r e) :
    MatchAt (Parity.code L z) a b :=
  ⟨s.rest,r.rest,s.change r e,_,s.code L,s.compare r e he,h⟩


end
end PhasePrices.Parity
