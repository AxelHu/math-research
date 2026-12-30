module

public import PriceFiber.Parts
public import PricePolar.Product

/-! Placing monochromatic products on the joint alphabet. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {m r a : ℕ}
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
variable {u v : Fin m → Table R V}

@[simp] theorem box_one : box (1 : Fin m → Table R V) = 1 := by
  simp [box]

theorem box_mul : box (u*v) = box u * box v := by
  simp only [box,Pi.mul_apply,map_mul,prod_mul_distrib]

theorem box_prod {I : Type*} (s : Finset I) (f : I → Fin m → Table R V) :
    box (∏ j ∈ s, f j) = ∏ j ∈ s, box (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,box_mul,ih]

theorem box_scale (c : Fin m → R) (u : Fin m → Table R V) :
    box (fun i => c i • u i) = (∏ i, c i) • box u := by
  simp only [box,push_scale,prod_smul]

theorem sum_box (u : Fin m → Table R V) :
    push R (remain V ∅) (box u) = ∏ i, u i := by
  simp only [box,map_prod,push_push,remain_slot,notMem_empty,ite_false,push_id_apply]

theorem box_aug (h : ∃ i, u i ∈ aug R V) : box u ∈ aug R (Fin m → V) := by
  obtain ⟨i,hi⟩ := h
  rw [mem_aug,box,map_prod]
  apply prod_eq_zero (mem_univ i)
  exact mem_aug.mp (push_aug _ hi)

variable {F : Fin a → Table R V → Prop} {c : Fin m} {M : Marks a}

def here (c : Fin m) (x : Table R V) (i : Fin m) := if i=c then x else 1

theorem here_box (c : Fin m) (x : Table R V) : box (here c x) = push R (slot V c) x := by
  rw [box,prod_eq_single c]
  · simp [here]
  · intro i _ hi
    simp [here,hi]
  · simp

theorem here_colored {x : Table R V} (h : Word F M x) :
    Colored F (dye c M) (here c x) := by
  intro i
  by_cases he : i = c
  · simpa [here,he] using h
  · simp [here,he]
    exact .nil

theorem colored_here (h : Colored F (dye c M) u) :
    u = here c (u c) ∧ Word F M (u c) := by
  constructor
  · funext i
    by_cases he : i = c
    · simp [here,he]
    · exact ((h i).empty (by simp [he])).trans (ite_eq_right he).symm
  · simpa using h c

end PhasePrices.Fiber
