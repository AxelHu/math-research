module
public import CommutingLifts.CollisionsRectState

/-!
# Transfer matrices for splitting an alphabet and rotating the second diagram
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


/-- Transfer matrix for one horizontal strip. -/
def strip (b c : ℕ) (x : R) : Matrix (Shape b c) (Shape b c) R :=
  Matrix.of fun u v => if Step u v then x^(area v - area u) else 0

def walk (b c : ℕ) (x : Fin n → R) : Matrix (Shape b c) (Shape b c) R :=
  (List.ofFn fun i => strip b c (x i)).prod

theorem snoc (x : Fin (n+1) → R) :
    walk b c x = walk b c (x ∘ Fin.castSucc) * strip b c (x (Fin.last n)) := by
  rw [walk,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  rfl

theorem cons (x : Fin (n+1) → R) :
    walk b c x = strip b c (x 0) * walk b c (x ∘ Fin.succ) := by
  rw [walk,List.ofFn_succ,List.prod_cons]
  rfl

theorem cut (x : Fin (n+r) → R) :
    walk b c x = walk b c (x ∘ Fin.castAdd r) * walk b c (x ∘ Fin.natAdd n) := by
  rw [walk,List.ofFn_add,List.prod_append]
  rfl

theorem no_steps (x : Fin 0 → R) : walk b c x = 1 := by simp [walk]

theorem strip_turn (x : R) (v u : Shape b c) :
    strip b c x (flipShape v) (flipShape u) = strip b c x u v := by
  simp only [strip,Matrix.of_apply,mirror_iff,flip_gap]

theorem reverse (x : Fin n → R) (v u : Shape b c) :
    walk b c (x ∘ Fin.rev) (flipShape v) (flipShape u) = walk b c x u v := by
  induction n generalizing u v with
  | zero =>
    rw [no_steps,no_steps,Matrix.one_apply,Matrix.one_apply]
    have he : flipShape v = flipShape u ↔ u = v := (turn b c).injective.eq_iff.trans eq_comm
    simp only [he]
  | succ n ih =>
    rw [cons,snoc x,Matrix.mul_apply,Matrix.mul_apply]
    refine (Equiv.sum_comp (turn b c) _).symm.trans (sum_congr rfl ?_)
    intro w _
    have he : (x ∘ Fin.rev) ∘ Fin.succ = (x ∘ Fin.castSucc) ∘ Fin.rev := by
      funext i
      simp [Fin.rev_succ]
    change strip b c _ (flipShape v) (flipShape w) *
      walk b c _ (flipShape w) (flipShape u) = _
    rw [he,strip_turn,ih,Function.comp_apply,Fin.rev_zero,mul_comm]

theorem separate (x : Fin (n+r) → R) :
    walk b c x 0 (full b c) = ∑ u, walk b c (x ∘ Fin.castAdd r) 0 u *
      walk b c ((x ∘ Fin.natAdd n) ∘ Fin.rev) 0 (flipShape u) := by
  rw [cut,Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  have he := reverse (x ∘ Fin.natAdd n) (full b c) u
  rw [flip_full] at he
  rw [he]

end Rect

end Collisions

end
end CommutingLifts
