module
public import CommutingLifts.CollisionsBumps

/-!
# A box times a rectangle, with all truncation conditions retained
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

theorem single_at {S : Type*} [AddCommMonoid S] (n j : ℕ) (a : S) :
    (∑ i : Fin n, if i.val = j then a else 0) = if j < n then a else 0 := by
  by_cases h : j < n
  · rw [ite_eq_left h,sum_eq_single_of_mem ⟨j,h⟩ (mem_univ _)]
    · simp
    exact fun _ _ hi => ite_eq_right (fun he => hi (Fin.ext he))
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem double_at {S : Type*} [AddCommMonoid S] (n : ℕ) {j i : ℕ} (h : j < i) (a : S) :
    (∑ v : Fin n, ∑ w : Fin n, if v.val = j ∧ w.val = i then a else 0) =
      if i < n then a else 0 := by
  have he (v : Fin n) :
      (∑ w : Fin n, if v.val = j ∧ w.val = i then a else 0) =
        if v.val = j then (if i < n then a else 0) else 0 := by
    by_cases hv : v.val = j
    · simpa only [hv,true_and,ite_true] using single_at n i a
    simp [hv]
  simp only [he,single_at]
  split_ifs <;> first | rfl | omega

theorem rect_bump (b n : ℕ) :
    raiseRow (Rect.rectangle b 1 n) b = Rect.rectangle (b+1) 1 n := by
  funext i
  simp only [raiseRow,Rect.rect_entry]
  split_ifs <;> omega

theorem bump_gap {i : Fin n} (hi : i.val ≠ 0) (hb : i.val ≠ b) :
    schurPoly R (raiseRow (Rect.rectangle b c n) i.val) = 0 := by
  let j : Fin n := ⟨i.val-1,by omega⟩
  apply repeated _ (show j.val+1=i.val by dsimp [j]; omega)
  simp only [raiseRow,Rect.rect_entry,j]
  split_ifs <;> omega

theorem one_strip (R : Type*) [CommRing R] [IsDomain R] (n c : ℕ) (hb : 0 < b) :
    lit R b (Rect.rectangle b c n) * column R 1 n =
      lit R b (raiseRow (Rect.rectangle b c n) 0) +
      lit R (b+1) (raiseRow (Rect.rectangle b c n) b) := by
  by_cases h : b ≤ n
  · have hn : 0 < n := by omega
    rw [lit,ite_eq_left h,add_box]
    have hs (i : Fin n) : schurPoly R (raiseRow (Rect.rectangle b c n) i.val) =
        (if i.val = 0 then schurPoly R (raiseRow (Rect.rectangle b c n) 0) else 0) +
        (if i.val = b then schurPoly R (raiseRow (Rect.rectangle b c n) b) else 0) := by
      split_ifs with hi hk hj
      · omega
      · rw [hi,add_zero]
      · rw [hj,zero_add]
      · rw [add_zero,bump_gap hi hj]
    simp only [hs,sum_add_distrib,single_at,ite_eq_left hn,lit,ite_eq_left h]
    rfl
  · simp [lit,h,show ¬b+1 ≤ n by omega]

theorem column_plus (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) (hb : 0 < b) :
    column R b n * column R 1 n =
      lit R b (raiseRow (Rect.rectangle b 1 n) 0) + column R (b+1) n := by
  rw [column,one_strip R n 1 hb,rect_bump]
  rfl

end Four

end Collisions

end
end CommutingLifts
