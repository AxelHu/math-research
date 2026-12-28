module
public import CommutingLifts.CollisionsOneStrip

/-!
# Two boxes in distinct rows of a rectangle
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



variable [IsDomain R] {c : ℕ}

def twice (b c n j i : ℕ) := raiseRow (raiseRow (Rect.rectangle b c n) j) i

/-- In a two-row increment of a rectangle, both chosen rows must be the
first available in their respective groups, or the determinant has two equal rows. -/
theorem two_locations {j i : Fin n} (hji : j < i)
    (h : schurPoly R (twice b c n j.val i.val) ≠ 0) :
    (j.val = 0 ∧ i.val = 1) ∨ (j.val = 0 ∧ i.val = b) ∨
      (j.val = b ∧ i.val = b+1) := by
  have hj : j.val = 0 ∨ j.val = b := by
    by_contra! h'
    let k : Fin n := ⟨j.val-1,by omega⟩
    apply h
    apply repeated _ (show k.val + 1 = j.val by dsimp [k]; omega)
    simp only [twice,raiseRow,Rect.rect_entry,k]
    split_ifs <;> omega
  have hi : i.val = j.val+1 ∨ i.val = b := by
    by_contra! h'
    let k : Fin n := ⟨i.val-1,by omega⟩
    apply h
    apply repeated _ (show k.val + 1 = i.val by dsimp [k]; omega)
    simp only [twice,raiseRow,Rect.rect_entry,k]
    split_ifs <;> omega
  omega

theorem two_terms (R : Type*) [CommRing R] [IsDomain R] (c : ℕ) (hb : 0 < b) (j i : Fin n) :
    (if j < i then schurPoly R (twice b c n j.val i.val) else 0) =
      (if j.val = 0 ∧ i.val = 1 then schurPoly R (twice b c n 0 1) else 0) +
      (if j.val = 0 ∧ i.val = b then
        (if b = 1 then 0 else schurPoly R (twice b c n 0 b)) else 0) +
      (if j.val = b ∧ i.val = b+1 then schurPoly R (twice b c n b (b+1)) else 0) := by
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    by_cases hj : j.val = 0
    · rw [hj,ite_eq_right (show ¬(0 = b ∧ i.val = b+1) by omega),add_zero]
      by_cases hi : i.val = 1
      · rw [hi]
        by_cases ht : b = 1
        · simp [ht]
        simp [Ne.symm ht]
      · by_cases he : i.val = b
        · rw [he]
          simp [show b ≠ 1 by omega]
        · have hz : schurPoly R (twice b c n j.val i.val) = 0 := by
            by_contra hc
            have := two_locations hji hc
            omega
          rw [hj] at hz
          simp [hi,he,hz]
    · simp only [hj,false_and,ite_false,zero_add]
      split
      · rename_i he
        rw [he.1,he.2]
      · by_contra hc
        have := two_locations hji hc
        omega
  · rw [ite_eq_right hji,ite_eq_right (show ¬(j.val=0 ∧ i.val=1) by omega),
      ite_eq_right (show ¬(j.val=0 ∧ i.val=b) by omega),
      ite_eq_right (show ¬(j.val=b ∧ i.val=b+1) by omega),add_zero,add_zero]

theorem two_strip (R : Type*) [CommRing R] [IsDomain R] (n c : ℕ) (hb : 0 < b) :
    lit R b (Rect.rectangle b c n) * column R 2 n =
      lit R (max b 2) (twice b c n 0 1) +
      (if b = 1 then 0 else lit R (b+1) (twice b c n 0 b)) +
      lit R (b+2) (twice b c n b (b+1)) := by
  by_cases h : b ≤ n
  · rw [lit,ite_eq_left h,add_two]
    change (∑ j : Fin n, ∑ i : Fin n, if j < i then
      schurPoly R (twice b c n j.val i.val) else 0) = _
    simp only [two_terms R c hb,sum_add_distrib,
      double_at n (show 0 < 1 by decide),double_at n hb,
      double_at n (show b < b+1 by omega),lit]
    split_ifs <;> first | rfl | omega
  · simp [lit,h,show ¬max b 2 ≤ n by omega,show ¬b+1 ≤ n by omega,
      show ¬b+2 ≤ n by omega]

end Four

end Collisions

end
end CommutingLifts
