module
public import CommutingLifts.PowerBridgeOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A Koszul complex on subsets, with explicit integral homotopies
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Lines

variable {R ι : Type*} [CommRing R]

theorem sum_cancel (M : ι → ι → R) (a : Finset ι)
    (diag : ∀ i, M i i = 0) (pair : ∀ i j, M i j + M j i = 0) :
    ∑ i ∈ a, ∑ j ∈ a, M i j = 0 := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [sum_insert hi, sum_insert hi, diag]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib, ih, add_zero, zero_add, ← sum_add_distrib]
    simp [pair]

variable [Fintype ι] [DecidableEq ι] (z y a : ι → R) (F : Finset ι → R)

def del (F : Finset ι → R) (S : Finset ι) : R :=
  ∑ i, down z y i F S

def hom (F : Finset ι → R) (S : Finset ι) : R :=
  ∑ j, up z a j F S

theorem down_sum (i : ι) (G : ι → Finset ι → R) (S : Finset ι) :
    down z y i (fun T => ∑ j, G j T) S = ∑ j, down z y i (G j) S := by
  by_cases h : i ∈ S <;> simp [down, h, mul_sum]

theorem up_sum (i : ι) (G : ι → Finset ι → R) (S : Finset ι) :
    up z a i (fun T => ∑ j, G j T) S = ∑ j, up z a i (G j) S := by
  by_cases h : i ∈ S <;> simp [up, h, mul_sum]

theorem complex :
    del z y (del z y F) = 0 := by
  funext S
  unfold del
  simp_rw [down_sum]
  exact sum_cancel (fun i j => down z y i (down z y j F) S) univ
    (fun i => down_square z y F i S) (fun i j => down_twice z y F i j S)

def entry : R :=
  ∑ i, a i * y i * derivative z i

theorem homotopy (S : Finset ι) :
    del z y (hom z a F) S + hom z a (del z y F) S = entry z y a * F S := by
  unfold del hom entry
  simp_rw [down_sum, up_sum]
  rw [sum_comm (f := fun i j => up z a i (down z y j F) S), ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, sum_eq_single i]
  · exact up_down z y a F i S
  · exact fun j _ h => exchange z y a F (Ne.symm h) S
  · simp

theorem annihilates (h : del z y F = 0) :
    del z y (hom z a F) = fun S => entry z y a * F S := by
  funext S
  simpa [h, hom, up] using homotopy z y a F S

end Lines

end PowerBridge

end
end CommutingLifts
