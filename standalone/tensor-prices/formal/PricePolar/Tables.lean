module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Integral tables and their images under additive observations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]


abbrev Table (R G : Type*) [CommRing R] := AddMonoidAlgebra R G

def pt (R : Type*) [CommRing R] (v : G) : Table R G := single v 1

def step (R : Type*) [CommRing R] (v : G) : Table R G := pt R v - 1

def push (R : Type*) [CommRing R] (f : G →+ H) : Table R G →+* Table R H :=
  mapDomainRingHom R f

@[simp] theorem pt_zero : pt R (0 : G) = 1 := rfl

theorem pt_sum (x y : G) : pt R (x + y) = pt R x * pt R y := by
  simp only [pt,single_mul_single,mul_one]

@[simp] theorem push_pt (f : G →+ H) (v : G) :
    push R f (pt R v) = pt R (f v) := by
  exact mapDomain_single

@[simp] theorem push_step (f : G →+ H) (v : G) :
    push R f (step R v) = step R (f v) := by
  rw [step, map_sub, map_one, push_pt, step]

theorem smul_unit (c : R) (z : Table R G) :
    c • z = single 0 c * z := by
  rw [← show c • (1 : Table R G) = single 0 c from by
    rw [one_def, smul_single', mul_one], smul_mul_assoc,one_mul]

@[simp] theorem push_scale (f : G →+ H) (c : R) (x : Table R G) :
    push R f (c • x) = c • push R f x := by
  rw [smul_unit, smul_unit, map_mul]
  congr 1
  simp only [push, mapDomainRingHom_apply, mapDomain_single, map_zero]

theorem push_push (f : H →+ B) (g : G →+ H) (x : Table R G) :
    push R f (push R g x) = push R (f.comp g) x := by
  exact DFunLike.congr_fun (mapDomainRingHom_comp f g).symm x

@[elab_as_elim]
theorem table_ind {P : Table R G → Prop} (z : Table R G)
    (point : ∀ x, P (pt R x))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : R) x, P x → P (a • x)) : P z :=
  AddMonoidAlgebra.induction_on z point add smul

@[simp] theorem push_id_apply (x : Table R G) :
    push R (.id G) x = x := by
  induction x using table_ind with
  | point v => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | smul a x hx => rw [push_scale,hx]

def aug (R G : Type*) [CommRing R] [AddCommGroup G] : Ideal (Table R G) :=
  RingHom.ker (push R (0 : G →+ G))

theorem mem_aug {x : Table R G} :
    x ∈ aug R G ↔ push R (0 : G →+ G) x = 0 := RingHom.mem_ker

@[simp] theorem step_mem (v : G) : step R v ∈ aug R G := by
  rw [mem_aug,step,map_sub,map_one,push_pt]
  simp

theorem push_aug (f : G →+ H) {x : Table R G} (hx : x ∈ aug R G) :
    push R f x ∈ aug R H := by
  rw [mem_aug, push_push, show (0 : H →+ H).comp f =
      f.comp (0 : G →+ G) by ext; simp, ← push_push, mem_aug.mp hx, map_zero]

theorem scalar_change (e : R →+* S) (c : R) (x : Table R G) :
    mapRingHom G e (c • x) = e c • mapRingHom G e x := by
  rw [smul_unit,smul_unit, map_mul, mapRingHom_single]

theorem push_change (e : R →+* S) (f : G →+ H) (x : Table R G) :
    mapRingHom H e (push R f x) = push S f (mapRingHom G e x) := by
  induction x using table_ind with
  | point v => simp only [pt,push,mapDomainRingHom_apply,mapDomain_single,mapRingHom_single]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x hx => rw [push_scale,scalar_change,hx,scalar_change,push_scale]

end PhasePrices.Polar
