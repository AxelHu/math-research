module
public import CommutingLifts.BicumulantsInduce
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Integral multiplication after cancelling the permutation orders
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Frobenius

namespace Frobenius
variable {B G : Type*} [Fintype B] [Fintype G] (t : B → G)

theorem factorials :
    Fintype.card (Allocation t) * (∏ i, Nat.card (Perm (Piece t i))) =
      Nat.card (Perm B) := by
  rw [Nat.card_eq_fintype_card,← Fintype.card_congr (coordinates t),
    Fintype.card_prod,Fintype.card_pi]
  exact congrArg (_ * ·) (prod_congr rfl fun _ _ => Nat.card_eq_fintype_card)

end Frobenius

theorem charZeroGr (K : Type*) [CommRing K] [CharZero K] : CharZero (Gr K) := by
  constructor
  intro m n h
  have ht := congrArg (fun f : Gr K => f.coeff 0) h
  simpa only [AddMonoidAlgebra.coeff_natCast,Finsupp.single_eq_same,Nat.cast_inj] using ht

namespace Packed
variable {B G : Type*} (D : Packed B G)

def diagram (i : G) : Packed (Piece D.tag i) Unit where
  tag _ := ()
  pos := D.inside i
  unique _ h := D.piece_injective i h
  lower j a h := by
    obtain ⟨k,hk⟩ := D.piece_lower i j a h
    exact ⟨k,rfl,hk⟩

variable [Fintype B] [Fintype G] (K : Type*) [Field K] [CharZero K]

theorem scale_index (n : ℕ) :
    index n (D.gradedTrace K) =
      (Nat.card (Perm B) : MvPolynomial (Fin n) (Gr K)) * MvPolynomial.map (extend K) (D.frob K n) := by
  rw [D.cycle_index,Nat.card_eq_fintype_card,nsmul_eq_mul]

def IsInduced : Prop :=
  ∀ g, D.gradedTrace K g =
    ∑ a, localTrace D.tag (fun i => (D.diagram i).gradedTrace K) a g

theorem product_of_induced (H : D.IsInduced K) (n : ℕ) :
    D.frob K n = ∏ i, (D.diagram i).frob K n := by
  have ht := Frobenius.induced _ _ n (D.gradedTrace K) H
  simp only [scale_index,nsmul_eq_mul,prod_mul_distrib,← Nat.cast_prod,← mul_assoc,
    ← Nat.cast_mul,factorials] at ht
  let := charZeroGr K
  have hp : (Nat.card (Perm B) : MvPolynomial (Fin n) (Gr K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos.ne')
  apply MvPolynomial.map_injective (extend K) (extend_injective K)
  rw [map_prod]
  exact mul_left_cancel₀ hp ht

end Packed

end Bicumulants

end
end CommutingLifts
