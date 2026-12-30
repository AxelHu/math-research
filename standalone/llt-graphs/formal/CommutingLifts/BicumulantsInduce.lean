module
public import CommutingLifts.BicumulantsCycleProduct

/-!
# Cycle index of a representation induced from the diagram blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres
namespace Frobenius
variable {B G R : Type*} (t : B → G) [Fintype B] [Fintype G]
  [CommRing R] (z : ∀ g, Perm (Piece t g) → R)

theorem index_product {X : G → Type*} [∀ i, Fintype (X i)]
    (n : ℕ) (w : ∀ i, Perm (X i) → R) :
    (∏ i, index n (w i)) =
      ∑ τ : ∀ i, Perm (X i), (MvPolynomial.C (∏ i, w i (τ i))) * ∏ i, cycle R n (τ i) := by
  unfold index
  rw [Fintype.prod_sum (κ := fun i => Perm (X i))
    (fun i σ => MvPolynomial.C (w i σ) * cycle R n σ)]
  simp only [map_prod,prod_mul_distrib]

def shifted (a : Allocation t) (τ : Internal t) : Perm B :=
  place t a * pack t τ * (place t a)⁻¹

def localTrace (a : Allocation t) (g : Perm B) : R :=
  ∑ τ : Internal t, if shifted t a τ = g then ∏ i, z i (τ i) else 0

theorem one_index (n : ℕ) (a : Allocation t) :
    index n (localTrace t z a) = ∏ i, index n (z i) := by
  rw [index_product (X := Piece t),index]
  simp only [localTrace,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro τ _
  rw [sum_eq_single_of_mem (shifted t a τ) (mem_univ _)]
  · rw [ite_eq_left rfl,shifted,cycle_conj,cycle_pack]
  · intro g _ h
    rw [ite_eq_right (Ne.symm h),map_zero,zero_mul]

theorem induced (n : ℕ) (Z : Perm B → R)
    (h : ∀ g, Z g = ∑ a, localTrace t z a g) :
    index n Z = Fintype.card (Allocation t) • ∏ i, index n (z i) := by
  unfold index
  simp only [h,map_sum,sum_mul]
  rw [sum_comm]
  change ∑ a : Allocation t, index n (localTrace t z a) = _
  simp only [one_index,sum_const,card_univ]
  rfl

end Frobenius

end Bicumulants

end
end CommutingLifts
