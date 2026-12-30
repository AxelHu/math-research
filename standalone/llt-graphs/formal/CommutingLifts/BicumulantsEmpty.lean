module
public import CommutingLifts.BicumulantsMain

/-!
# The empty component contributes one on every alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Fibres Frobenius Alternant
namespace Packed

variable {B G : Type*} [Fintype B] [IsEmpty B] [Fintype G] (D : Packed B G)
  (K : Type*) [Field K] [CharZero K]

omit [Fintype G] in
theorem top_empty (u v : Word B G) : D.blank.top u v = 1 := by
  have h : v.whereTo = u.whereTo := Subsingleton.elim _ _
  rw [Board.top,ite_eq_left h,trace,Fintype.sum_eq_single (1 : Perm B)]
  · rw [ite_eq_left (fun i => isEmptyElim i),map_one]
    rfl
  · intro g h
    exact (h (Subsingleton.elim _ _)).elim

theorem trace_empty (g : Perm B) : D.gradedTrace K g = 1 := by
  let x : Unit → Word B G := fun _ => ⟨D.tag,D.pos⟩
  have hi : (1 : Matrix Unit Unit K) *
      Matrix.of (fun i j : Unit => (D.blank.top (x i) (x j) : K)) = 1 := by
    rw [one_mul]
    ext i j
    simp [D.top_empty]
  have hc : Fintype.card Unit = Fintype.card (Perm B) := by simp
  rw [D.trace_formula x x 1 hi hc]
  simp [diagonalEntry,D.top_empty,Word.wt]
  rfl

theorem frob_empty (n : ℕ) : D.frob K n = 1 := by
  apply MvPolynomial.map_injective (extend K) (extend_injective K)
  rw [map_one]
  have hc := D.cycle_index K n
  rw [Fintype.card_eq_one_iff.mpr ⟨1, fun _ => Subsingleton.elim _ _⟩,one_smul] at hc
  rw [← hc,Frobenius.index,Fintype.sum_eq_single (1 : Perm B)]
  · have w : B → Fin n := isEmptyElim
    have h : expVec (freq w) = 0 := by
      ext i
      change freq w i = 0
      simp [freq]
    rw [D.trace_empty,map_one,one_mul,cycle_eq,Fintype.sum_eq_single w]
    · rw [ite_eq_left (Stock.young w).one_mem,h]
      rfl
    · intro x hx
      exact (hx (Subsingleton.elim _ _)).elim
  · intro g hg
    exact (hg (Subsingleton.elim _ _)).elim

theorem factors_empty (n : ℕ) : D.factors K n = 1 :=
  prod_eq_one fun i _ => (D.diagram i).frob_empty K n

end Packed

end Bicumulants

end
end CommutingLifts
