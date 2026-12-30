module
public import PriceParity.Factor

@[expose] public section

/-!
# Solving the feedback equation

The diagonal block is measured on the last alphabet. Feeding its
output back into its input defines an actual linear isomorphism on
the remaining registers. All output shifts are included.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable (e : (X × Z) ≃ₗ[K] (Y × Z))

def last : End K Z := (LinearMap.snd K Y Z).comp
  (e.toLinearMap.comp (LinearMap.inr K X Z))

def enter : X →ₗ[K] Z := (LinearMap.snd K Y Z).comp
  (e.toLinearMap.comp (LinearMap.inl K X Z))

lemma last_eq (z : Z) : last e z = (e (0,z)).2 := rfl

lemma enter_eq (x : X) : enter e x = (e (x,0)).2 := rfl

lemma block_eq (x : X) (z : Z) : (e (x,z)).2 = enter e x + last e z := by
  have hh : (x,z) = (x,0) + (0,z) := by simp
  rw [hh,map_add]
  rfl

variable (ha : IsUnit (1-last e))

def solveMap : Z ≃ₗ[K] Z :=
  (LinearEquiv.ofBijective _ ((End.isUnit_iff _).mp ha)).symm

lemma solve_eq (x : X) (t : Z) (z : Z) :
    (e (x,z)).2 + t = z ↔ z = solveMap e ha (enter e x + t) := by
  let d := LinearEquiv.ofBijective _ ((End.isUnit_iff _).mp ha)
  rw [block_eq,show solveMap e ha = d.symm from rfl,d.eq_symm_apply]
  change enter e x + last e z + t = z ↔ z - last e z = enter e x + t
  rw [sub_eq_iff_eq_add,eq_comm,add_right_comm]

def insertMap : X →ₗ[K] X × Z :=
  LinearMap.id.prod ((solveMap e ha).toLinearMap.comp (enter e))

def remaining : X →ₗ[K] Y :=
  (LinearMap.fst K Y Z).comp (e.toLinearMap.comp (insertMap e ha))

lemma solved (x : X) : e (insertMap e ha x) = (remaining e ha x,(insertMap e ha x).2) := by
  refine Prod.ext rfl ?_
  have hz := (solve_eq e ha x 0 ((insertMap e ha x).2)).mpr (by rw [add_zero]; rfl)
  rwa [add_zero] at hz

lemma unique_solution (x : X) (z : Z) (hz : (e (x,z)).2 = z) :
    insertMap e ha x = (x,z) := by
  have hr := (solve_eq e ha x 0 z).mp (by rw [add_zero]; exact hz)
  rw [add_zero] at hr
  exact Prod.ext rfl hr.symm

variable (hb : IsUnit (1-last e.symm))

lemma inverse_remaining (x : X) : remaining e.symm hb (remaining e ha x) = x := by
  have he := e.symm_apply_eq.mpr (solved e ha x).symm
  have hu := unique_solution e.symm hb (remaining e ha x) ((insertMap e ha x).2)
    (congrArg Prod.snd he)
  change (e.symm (insertMap e.symm hb (remaining e ha x))).1 = _
  rw [hu,he]
  rfl

def close : X ≃ₗ[K] Y :=
  { toLinearMap := remaining e ha
    invFun := remaining e.symm hb
    left_inv := inverse_remaining e ha hb
    right_inv := inverse_remaining e.symm hb ha }

def offset (t : Y × Z) : Y := (e (0,solveMap e ha t.2)).1 + t.1

lemma close_eq (x : X) (t : Y × Z) :
    e (x,solveMap e ha (enter e x + t.2)) + t =
      (close e ha hb x + offset e ha t,solveMap e ha (enter e x + t.2)) := by
  apply Prod.ext
  · rw [map_add (solveMap e ha),
      show (x,solveMap e ha (enter e x) + solveMap e ha t.2) =
        insertMap e ha x + (0,solveMap e ha t.2) from Prod.ext (add_zero _).symm rfl,
      map_add e,solved,Prod.fst_add,Prod.fst_add,add_assoc]
    rfl
  exact (solve_eq e ha x t.2 _).mpr rfl

end
end PhasePrices.Parity
