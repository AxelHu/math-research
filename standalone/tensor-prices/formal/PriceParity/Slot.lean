module
public import PriceParity.Powers

@[expose] public section

/-!
# Coordinates of individual summands

A slot is an exact decomposition of the alphabet, with the selected
summand in the final position. Changing slots in a comparison does
not change the two full phases or discard their translations.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

structure Slot (a z : Code K I) where
  rest : Code K I
  e : (rest.space × a.space) ≃ₗ[K] z.space
  raw : ∀ w, together rest.phase a.phase w = z.phase (fun i => e (w i))

variable {a b z v : Code K I}

def Slot.ins (s : Slot a z) : a.space →ₗ[K] z.space :=
  s.e.toLinearMap.comp (LinearMap.inr K _ _)

def Slot.out (s : Slot a z) : z.space →ₗ[K] a.space :=
  (LinearMap.snd K _ _).comp s.e.symm.toLinearMap

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma Slot.retract (s : Slot a z) : s.out.comp s.ins = LinearMap.id :=
  LinearMap.ext fun x => congrArg Prod.snd (s.e.symm_apply_apply (0,x))

def Slot.head (a z : Code K I) : Slot a (z.sum a) where
  rest := z
  e := LinearEquiv.refl K _
  raw _ := rfl

def Slot.extend (s : Slot a z) (b : Code K I) : Slot a (z.sum b) where
  rest := s.rest.sum b
  e := ((LinearEquiv.prodAssoc K s.rest.space b.space a.space).trans
    ((LinearEquiv.refl K _).prodCongr (LinearEquiv.prodComm K b.space a.space))).trans
      ((LinearEquiv.prodAssoc K _ _ _).symm.trans (s.e.prodCongr (LinearEquiv.refl K _)))
  raw w := by
    change (s.rest.phase (fun i => (w i).1.1) + b.phase (fun i => (w i).1.2)) +
      a.phase (fun i => (w i).2) =
      z.phase (fun i => s.e ((w i).1.1,(w i).2)) + b.phase (fun i => (w i).1.2)
    rw [← s.raw (fun i => ((w i).1.1,(w i).2)),add_right_comm]
    rfl

lemma Slot.code (L : J → I → K) (s : Slot a z) :
    Parity.code L s.rest + Parity.code L a = Parity.code L z := by
  rw [code_sum,code_eq]
  refine ⟨s.e,0,congrArg (cls L) (funext fun w => ?_)⟩
  change together _ _ w = _
  refine (s.raw w).trans ?_
  simp [affine]
  rfl

def Slot.change (s : Slot a z) (r : Slot b v) (e : z.space ≃ₗ[K] v.space) :
    (s.rest.space × a.space) ≃ₗ[K] (r.rest.space × b.space) :=
  (s.e.trans e).trans r.e.symm

lemma Slot.compare (s : Slot a z) (r : Slot b v) (e : z.space ≃ₗ[K] v.space)
    {t : I → v.space} (he : cls L z.phase = cls L (affine v.phase e.toLinearMap t)) :
    cls L (together s.rest.phase a.phase) =
      cls L (affine (together r.rest.phase b.phase) (s.change r e).toLinearMap
        (fun i => r.e.symm (t i))) := by
  let x := post s.e.toLinearMap (identity L)
  have h := pull he x
  refine Eq.trans (congrArg (cls L) (funext s.raw)) (Eq.trans h ?_)
  apply congrArg (cls L)
  funext w
  change v.phase (fun i => e (s.e (w i)) + t i) =
    together _ _ (fun i => r.e.symm (e (s.e (w i))) + r.e.symm (t i))
  rw [r.raw]
  simp

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma Slot.main (s : Slot a z) (r : Slot b v) (e : z.space ≃ₗ[K] v.space) :
    mainBlock (s.change r e) = r.out.comp (e.toLinearMap.comp s.ins) := rfl


end
end PhasePrices.Parity
