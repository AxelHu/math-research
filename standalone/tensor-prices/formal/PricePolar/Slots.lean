module

public import PricePolar.Tables
public import Mathlib.Algebra.BigOperators.Fin

/-! Joint letters and the table for a mixed finite difference. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}


open Finset

def axes (n : ℕ) (L : G →+ H) : (Fin n → G) →+ (Fin n → H) :=
  AddMonoidHom.mk' (fun x i => L (x i)) fun x y => by ext; simp

def slot (G : Type*) [AddCommGroup G] (i : Fin n) : G →+ (Fin n → G) :=
  AddMonoidHom.single (fun _ => G) i

def remain (G : Type*) [AddCommGroup G] (s : Finset (Fin n)) : (Fin n → G) →+ G :=
  AddMonoidHom.mk' (fun x => ∑ i ∈ univ \ s, x i) fun x y => by
    simp [sum_add_distrib]

theorem axes_slot (L : G →+ H) (i : Fin n) :
    (axes n L).comp (slot G i) = (slot H i).comp L := by
  apply AddMonoidHom.ext
  intro v
  funext j
  change L ((Pi.single i v : Fin n → G) j) = (Pi.single i (L v) : Fin n → H) j
  by_cases h : j = i <;> simp [h]

theorem remain_slot (s : Finset (Fin n)) (i : Fin n) :
    (remain G s).comp (slot G i) = if i ∈ s then 0 else .id G := by
  ext v
  rw [AddMonoidHom.comp_apply]
  change ∑ j ∈ univ \ s, Pi.single i v j = _
  by_cases h : i ∈ s <;> simp [Pi.single_apply,h]

theorem remain_axes (s : Finset (Fin n)) (L : G →+ H) :
    (remain H s).comp (axes n L) = L.comp (remain G s) := by
  apply AddMonoidHom.ext
  intro x
  change ∑ i ∈ univ \ s, L (x i) = L (∑ i ∈ univ \ s, x i)
  rw [map_sum]

def polar (R : Type*) [CommRing R] (n : ℕ) :
    Table R (Fin n → G) →+ Table R G where
  toFun x := ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : Table R G) ^ s.card * push R (remain G s) x
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem polar_apply (x : Table R (Fin n → G)) :
    polar R n x = ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : Table R G) ^ s.card * push R (remain G s) x := rfl

theorem polar_change (e : R →+* S) (x : Table R (Fin n → G)) :
    mapRingHom G e (polar R n x) =
      polar S n (mapRingHom (Fin n → G) e x) := by
  simp only [polar_apply,map_sum,map_mul,map_pow,map_neg,map_one,push_change]

theorem polar_push (L : G →+ H) (x : Table R (Fin n → G)) :
    push R L (polar R n x) = polar R n (push R (axes n L) x) := by
  simp only [polar_apply,map_sum,map_mul,map_pow,map_neg,map_one,push_push,remain_axes]

theorem polar_scale (c : R) (x : Table R (Fin n → G)) :
    polar R n (c • x) = c • polar R n x := by
  simp only [polar_apply,Finset.smul_sum,push_scale,mul_smul_comm]

end PhasePrices.Polar
