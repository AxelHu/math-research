module

public import PricePolar.Slots

/-! Separated tables and multiplication in the group ring. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}


open Finset

theorem pt_sum_on (s : Finset (Fin n)) (x : Fin n → G) :
    pt R (∑ i ∈ s, x i) = ∏ i ∈ s, pt R (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,pt_sum,ih]

theorem polar_pt (x : Fin n → G) :
    polar R n (pt R x) = ∏ i, step R (x i) := by
  simp only [step,polar_apply,push_pt,Finset.prod_sub,prod_const_one,mul_one]
  apply Finset.sum_congr rfl
  intro s _
  rw [← pt_sum_on]
  rfl

def box (x : Fin n → Table R G) : Table R (Fin n → G) :=
  ∏ i, push R (slot G i) (x i)

theorem push_box (L : G →+ H) (x : Fin n → Table R G) :
    push R (axes n L) (box x) = box (fun i => push R L (x i)) := by
  simp only [box,map_prod,push_push,axes_slot]

theorem polar_box (x : Fin n → Table R G) (hx : ∀ i, x i ∈ aug R G) :
    polar R n (box x) = ∏ i, x i := by
  rw [polar_apply,Finset.sum_eq_single ∅]
  · simp only [box,map_prod,push_push,remain_slot,notMem_empty,ite_false,
      push_id_apply,card_empty,pow_zero,one_mul]
  · intro s _ hs
    obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
    apply mul_eq_zero_of_right
    rw [box,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [push_push,remain_slot,ite_eq_left hi,mem_aug.mp (hx i)]
  · simp

theorem steps_pow (x : Fin n → G) : (∏ i, step R (x i)) ∈ aug R G ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Fin.prod_univ_succ]
    exact Ideal.mul_mem_mul (step_mem _) (ih fun i => x i.succ)

theorem polar_mem (x : Table R (Fin n → G)) :
    polar R n x ∈ aug R G ^ n := by
  induction x using table_ind with
  | point v => rw [polar_pt]; exact steps_pow _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx =>
    rw [polar_scale,smul_unit]
    exact Ideal.mul_mem_left _ _ hx

def joined (x : Table R G) (z : Fin d → Table R G) : Table R (Fin (d+1) → G) :=
  box (Fin.cons x z)

theorem joined_eq (w : Table R G) (z : Fin d → Table R G) :
    joined w z = push R (slot G (0 : Fin (d+1))) w *
      ∏ i, push R (slot G i.succ) (z i) := by
  simp only [joined,box,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem polar_joined {w : Table R G} {z : Fin d → Table R G} (hw : w ∈ aug R G)
    (hz : ∀ i, z i ∈ aug R G) :
    polar R (d+1) (joined w z) = w * ∏ i, z i := by
  rw [joined,polar_box,Fin.prod_univ_succ]
  · simp
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa
    · simpa using hz j

end PhasePrices.Polar
