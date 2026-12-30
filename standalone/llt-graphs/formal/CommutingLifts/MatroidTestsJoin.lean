module
public import CommutingLifts.MatroidTestsBinary

/-!
# Joining groups without adding any accidental inversions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Rooks

variable {s : ℕ} {V W : Type*} [Fintype V]
    (R : Rooks s V) (S : Rooks s W) (o : OrderCode s)

def offset := univ.sup R.level + 1

theorem separated (i : V) (j : W) : R.level i < R.offset + S.level j :=
  Nat.lt_add_right _ (Nat.lt_succ_of_le (le_sup (f := R.level) (mem_univ i)))

def join : Rooks s (V ⊕ W) where
  tag := Sum.elim R.tag S.tag
  level := Sum.elim R.level fun v => R.offset + S.level v
  bit := Sum.elim R.bit S.bit
  unique i := by
    cases i with
    | inl i =>
      rintro (j|j) h e
      · exact congrArg Sum.inl (R.unique _ _ h e)
      · exact False.elim ((R.separated S i j).ne e)
    | inr i =>
      rintro (j|j) h e
      · exact False.elim ((R.separated S j i).ne' e)
      · exact congrArg Sum.inr (S.unique _ _ h (Nat.add_left_cancel e))

variable [Fintype W]

theorem join_inv (w : V ⊕ W → Fin 2) :
    (R.join S).inversions o w =
      R.inversions o (w ∘ Sum.inl) + S.inversions o (w ∘ Sum.inr) := by
  have hl (i j) := (R.separated S i j).ne
  have hr (j i) := (R.separated S i j).ne'
  simp only [inversions, Fintype.sum_sum_type, join, before, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, hl, hr, false_and, ite_false,
    sum_const_zero, add_zero, zero_add, add_right_inj]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> rename_i h <;> simp [h]

theorem join_test (f : Bag s → ℤ) (x y : ℤ) :
    (R.join S).test o f x y =
      R.test o (fun m => S.test o (fun n => f (m+n)) x y) x y := by
  let _ : DecidableEq (V ⊕ W) := Classical.typeDecidableEq _
  let e := Equiv.sumArrowEquivProdArrow V W (Fin 2)
  refine (Fintype.sum_equiv e _ (fun z => word x y (e.symm z) *
    f ((R.join S).inversions o (e.symm z))) (fun w => by rw [e.symm_apply_apply])).trans ?_
  rw [Fintype.sum_prod_type, test]
  refine sum_congr rfl fun u _ => ?_
  rw [test, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [join_inv, ← mul_assoc]
  congr 2
  rw [word, Fintype.prod_sum_type]
  rfl

omit [Fintype W] in
theorem surj (h : Function.Surjective S.tag) :
    Function.Surjective (R.join S).tag := by
  intro a
  obtain ⟨j,rfl⟩ := h a
  exact ⟨Sum.inr j,rfl⟩

def fillers {U : Type*} (t : U ↪ Clr s) : Rooks s U where
  tag := t
  level i := (o (t i)).val
  bit _ := 0
  unique _ _ h _ := t.injective h

theorem sparse (h : Function.Injective R.level) (f : Bag s → ℤ) (x y : ℤ) :
    R.test o f x y = (x+y)^Fintype.card V * f 0 := by
  have hz (w : V → Fin 2) : R.inversions o w = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right fun ht => ?_
    exact ht.2.2.ne (congrArg w (h ht.1).symm)
  rw [test]
  simp_rw [hz]
  rw [← sum_mul]
  have hw := Fintype.prod_sum (κ := fun _ : V => Fin 2) (fun _ => ![x,y])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    prod_const, card_univ] at hw
  exact congrArg (· * f 0) hw.symm

end Rooks

end MatroidTests

end
end CommutingLifts
