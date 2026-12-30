module

public import PriceFiber.Root

/-! Projection forgets the terms missing even one slot. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V]
variable {m n r : ℕ}


theorem polar_missing (j : Fin m) (x : Table R (Fin m → V)) :
    polar R m (push R (oneAxis j 0) x) = 0 := by
  induction x using table_ind with
  | point v =>
    rw [push_pt,polar_pt]
    apply prod_eq_zero (mem_univ j)
    change step R (if j=j then (0 : V →+ V) (v j) else v j) = 0
    simp [step]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | smul c x hx => rw [push_scale,polar_scale,hx,smul_zero]

theorem polar_of_one (v : Fin m → Table R V) {j : Fin m} (h : v j = 1) :
    polar R m (box v) = 0 := by
  have ht := one_box j (0 : V →+ V) v 1 (by rw [h,map_one,one_smul])
  rw [one_smul] at ht
  conv => lhs; rw [← ht]
  exact polar_missing j _

end PhasePrices.Fiber
