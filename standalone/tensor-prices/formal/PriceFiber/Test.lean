module

public import PriceFiber.Weights

/-! Applying an eigentest at one nested coordinate. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V]
variable {m n r : ℕ}


def oneAxis (c : Fin m) (g : V →+ V) : (Fin m → V) →+ (Fin m → V) :=
  AddMonoidHom.mk' (fun v j => if j = c then g (v j) else v j) (by
    intro x y
    ext j
    by_cases h : j = c <;> simp [h])

theorem one_slot (c j : Fin m) (g : V →+ V) :
    (oneAxis c g).comp (slot V j) =
      (slot V j).comp (if j=c then g else AddMonoidHom.id V) := by
  ext x i
  change (if i = c then g (Pi.single (M := fun _ : Fin m => V) j x i) else Pi.single (M := fun _ : Fin m => V) j x i) =
    Pi.single (M := fun _ : Fin m => V) j ((if j=c then g else AddMonoidHom.id V) x) i
  by_cases hi : i = j
  · subst i
    by_cases h : j = c <;> simp [h]
  · simp [hi]

theorem one_box (c : Fin m) (g : V →+ V) (f : Fin m → Table R V) (a : R)
    (h : push R g (f c) = a • f c) :
    push R (oneAxis c g) (box f) = a • box f := by
  let v := fun j => (if j=c then a else 1) • f j
  have hv : push R (oneAxis c g) (box f) = box v := by
    rw [box,box,map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [push_push,one_slot,← push_push]
    by_cases hj : j = c
    · subst j
      simp [v,h]
    · simp [v,hj,push_id_apply]
  rw [hv]
  unfold v
  rw [box_scale]
  simp

end PhasePrices.Fiber
