module
public import CommutingLifts.CollisionsTwoStrip
public import CommutingLifts.CollisionsTrail

/-!
# Integral Schur identities for the counterexamples
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset MvPolynomial
open scoped Classical

namespace Four

variable {R : Type*} [CommRing R] {n b : ℕ}



variable [IsDomain R]

def hookRows (b c : ℕ) (i : Fin n) := if i.val = 0 then c else if i.val < b then 1 else 0

def hook (R : Type*) [CommRing R] (b c n : ℕ) :=
  lit R b (hookRows (n := n) b c)

theorem hook_mono {c : ℕ} (hc : 0 < c) : Antitone (hookRows (n := n) b c) := by
  intro i j h
  simp only [hookRows]
  split_ifs <;> omega

theorem add_first (hb : 0 < b) :
    first (letters R n) * column R b n = hook R b 2 n + column R (b+1) n := by
  rw [e1,mul_comm,column_plus R n hb,hook]
  have he : raiseRow (Rect.rectangle b 1 n) 0 = hookRows b 2 := by
    funext i
    simp only [raiseRow,Rect.rect_entry,hookRows]
    split_ifs <;> omega
  rw [he]

theorem e12 :
    first (letters R n) * second (letters R n) =
      hook R 2 2 n + third (letters R n) := by
  rw [e2,e3,add_first (by decide)]

theorem e13 :
    first (letters R n) * third (letters R n) =
      hook R 3 2 n + fourth (letters R n) := by
  rw [e3,e4,add_first (by decide)]

theorem h2 :
    first (letters R n) ^ 2 - second (letters R n) =
      lit R 1 (Rect.rectangle 1 2 n) := by
  have he : hookRows (n := n) 1 2 = Rect.rectangle 1 2 n := by
    funext i
    simp only [hookRows,Rect.rect_entry]
    split_ifs <;> omega
  have h := add_first (R := R) (n := n) (show 0 < 1 by decide)
  rw [← e1,hook,he,← e2] at h
  rw [pow_two,h,add_sub_cancel_right]

theorem e22 :
    second (letters R n) ^ 2 =
      lit R 2 (Rect.rectangle 2 2 n) + first (letters R n) * third (letters R n) := by
  have h0 : twice 2 1 n 0 1 = Rect.rectangle 2 2 n := by
    funext i
    simp only [twice,raiseRow,Rect.rect_entry]
    split_ifs <;> omega
  have h1 : twice 2 1 n 0 2 = hookRows 3 2 := by
    funext i
    simp only [twice,raiseRow,Rect.rect_entry,hookRows]
    split_ifs <;> omega
  have h2 : twice 2 1 n 2 3 = Rect.rectangle 4 1 n := by
    rw [twice,rect_bump 2 n,rect_bump 3 n]
  rw [e13,e2,e4,pow_two]
  change lit R 2 (Rect.rectangle 2 1 n) * column R 2 n = _
  rw [two_strip R n 1 (by decide),ite_eq_right (by decide),
    h0,h1,h2,add_assoc]
  rfl

theorem h2e2 :
    (first (letters R n) ^ 2 - second (letters R n)) * second (letters R n) =
      hook R 2 3 n + hook R 3 2 n := by
  have h0 : twice 1 2 n 0 1 = hookRows 2 3 := by
    funext i
    simp only [twice,raiseRow,Rect.rect_entry,hookRows]
    split_ifs <;> omega
  have h1 : twice 1 2 n 1 2 = hookRows 3 2 := by
    funext i
    simp only [twice,raiseRow,Rect.rect_entry,hookRows]
    split_ifs <;> omega
  rw [h2,e2,two_strip R n 2 (by decide),ite_eq_left rfl,add_zero,h0,h1]
  rfl

theorem cycle_schur (q : MvPolynomial (Fin n) R) :
    complete (letters R n) q - 3 * path (letters R n) q +
        3 * first (letters R n) * edge (letters R n) q - first (letters R n) ^ 3 =
      (q-1)^2 * (hook R 2 2 n + (q-1) * column R 3 n) := by
  rw [cycle,e12,add_sub_cancel_right,e3]

theorem triangle_vs_trail_schur (q : MvPolynomial (Fin n) R) :
    first (letters R n) * complete (letters R n) q - trail (letters R n) q =
      (q-1)^2 * (hook R 2 3 n + q * hook R 3 2 n) := by
  rw [triangle_vs_trail,h2e2,e13,add_sub_cancel_right]
  ring

end Four

end Collisions

end
end CommutingLifts
