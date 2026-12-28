module
public import CommutingLifts.ModularDefectNonhook
public import CommutingLifts.ModularDefectTheorems

/-!
# The exact weakened modular law in every Schur component, including the equality test
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


open Polynomial Cumulants.Alternant

def exceptional (h : Fin n → ℕ) (a : Fin n) := univ.filter fun x => h x = a.val

variable {h : Fin n → ℕ} {a b j : Fin n}
    (hm : Monotone h) (hab : a.val + 1 = b.val) (hbj : b < j)
    (ha : h a + 1 = j.val) (hb : h b = j.val)
    {lam : Fin m → ℕ} (hp : Antitone lam)

include hm hab hbj ha hb in
theorem local_twins : (edges (remove h a b)).Twins a b j (exceptional h a) := by
  refine ⟨(localTrial hm hab hbj ha hb).tri,?_,?_,?_,?_⟩
  · intro x y hy
    exact ite_eq_right (fun e => hy.not_gt e.1)
  · intro x hx
    have := (mem_filter.mp hx).2
    by_contra! g
    have := hm g
    omega
  · intro x hx hy
    simp only [edges,remove,hy,ite_false,exceptional,mem_filter,mem_univ,true_and]
    by_cases e : x < a
    · split_ifs <;> omega
    · have := hm (le_of_not_gt e)
      split_ifs <;> omega
  · intro y hy hz
    simp only [edges,remove,show a ≠ b by omega,ite_true,ite_false]
    split_ifs <;> omega

include hm hab hbj ha hb hp in
theorem local_value :
    quadratic ((1+X) * schurCoeff lam ((edges h).fillingSum m) -
      X * schurCoeff lam ((edges (remove h a b)).fillingSum m) -
      schurCoeff lam ((edges (remove h b a)).fillingSum m)) =
      ((exceptional h a).card : ℤ) * Tableau.square n lam := by
  have e := Tableau.local_mass hp (local_twins hm hab hbj ha hb)
  rw [defect,endBoard,removal hbj ha hb,extension hab hbj ha hb] at e
  rw [determinant,determinant,determinant]
  exact e

include hm hab hbj ha hb hp in
theorem local_exact :
    ∃ P : ℕ[X], (X-1)^2 * P.map (Nat.castRingHom ℤ) =
      (1+X) * schurCoeff lam ((edges h).fillingSum m) -
      X * schurCoeff lam ((edges (remove h a b)).fillingSum m) -
      schurCoeff lam ((edges (remove h b a)).fillingSum m) ∧
      P.eval 1 = (exceptional h a).card * Tableau.square n lam := by
  obtain ⟨P,hP⟩ := modular hm hab hbj ha hb hp
  refine ⟨P,hP,?_⟩
  have he := local_value hm hab hbj ha hb hp
  rw [← hP,quadratic_product,eval_one_map] at he
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul]
  exact he

include hm hab hbj ha hb hp in
theorem local_strict (sz : ∑ i, lam i = n) :
    ((1+X) * schurCoeff lam ((edges h).fillingSum m) -
      X * schurCoeff lam ((edges (remove h a b)).fillingSum m) -
      schurCoeff lam ((edges (remove h b a)).fillingSum m) ≠ 0) ↔
    (exceptional h a).Nonempty ∧ Tableau.Nonhook lam := by
  have pos := modular hm hab hbj ha hb hp
  rw [Ne,← quadratic_zero pos,local_value hm hab hbj ha hb hp,
    ← card_pos, ← Tableau.square_pos hp sz]
  simp [mul_eq_zero,Nat.pos_iff_ne_zero]

end Board

end ModularDefect

end
end CommutingLifts
