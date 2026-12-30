module
public import CommutingLifts.BicumulantsComponents

/-!
# The global dual basis and diagonal by allocation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix Fibres
namespace Packed
variable {B G K : Type*} [Fintype B] [Fintype G] [Field K]
  (D : Packed B G) (r c : D.Table) (U : D.Inverses K)

def orientation (K : Type*) [Field K] (a : Allocation D.tag) : K :=
  ((Perm.sign (place D.tag a) : ℤ) : K)

omit [Fintype G] in
theorem orientation_ne (K : Type*) [Field K] (a : Allocation D.tag) :
    D.orientation K a ≠ 0 :=
  IsUnit.ne_zero ((Perm.sign (place D.tag a)).isUnit.map (Int.castRingHom K))

abbrev FullIndex := Allocation D.tag × Internal D.tag

def dualTable : Matrix D.FullIndex D.FullIndex K :=
  Square.copies (fun a => (D.orientation K a)⁻¹) (Square.tensor U)

theorem assembled (h : ∀ i, U i * D.atom K r c i = 1) :
    D.dualTable U * (.of fun j k => (D.blank.top (D.fill r j) (D.fill c k) : K)) = 1 := by
  rw [D.split_matrix]
  exact Square.left_copies (D.orientation K) (Square.tensor U)
    (Square.tensor (D.atom K r c)) (D.orientation_ne K)
    (Square.left_tensor U _ h)

theorem trace_full [CharZero K] (h : ∀ i, U i * D.atom K r c i = 1) (g : Perm B) :
    D.gradedTrace K g =
      ∑ a : Allocation D.tag, ∑ j : Internal D.tag, AddMonoidAlgebra.single (D.fill c (a,j)).wt
        (D.diagonalEntry (D.fill r) (D.fill c) (D.dualTable U) g (a,j)) := by
  rw [D.trace_formula _ _ _ (D.assembled r c U h) (Fintype.card_congr (coordinates D.tag)),
    Fintype.sum_prod_type]

theorem diagonal_formula (a : Allocation D.tag) (j : Internal D.tag) (g : Perm B) :
    D.diagonalEntry (D.fill r) (D.fill c) (D.dualTable U) g (a,j) =
      (D.orientation K a)⁻¹ * ∑ k : Internal D.tag, (Square.tensor U) j k *
        (D.blank.top (D.fill r (a,k)) ((D.fill c (a,j)).act g⁻¹) : K) := by
  exact Square.cancel_copies (D.orientation K) (Square.tensor U)
    (fun l => (D.blank.top (D.fill r l) ((D.fill c (a,j)).act g⁻¹) : K)) a j

end Packed

end Bicumulants

end
end CommutingLifts
