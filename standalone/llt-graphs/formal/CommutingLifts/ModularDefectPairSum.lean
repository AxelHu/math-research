module
public import CommutingLifts.ModularDefectWordPair
public import CommutingLifts.CumulantsEnumerate

/-!
# Summing the four-letter witness polynomial over an arbitrary stock
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Equiv

namespace Board

variable {n m : ℕ} {W : Board (Fin n)} {a b j : Fin n} {U : Finset (Fin n)}
    {L : Type*} [LinearOrder L]


open Polynomial
variable [Fintype L]

def relabel (A : Stock (Fin n) L) (g : Perm (Fin n)) : Perm A.Word where
  toFun w := A.act w g
  invFun w := A.act w g⁻¹
  left_inv w := by simp only [← A.act_mul,mul_inv_cancel,A.act_one]
  right_inv w := by simp only [← A.act_mul,inv_mul_cancel,A.act_one]

omit [LinearOrder L] in
theorem changed (A : Stock (Fin n) L) (g : Perm (Fin n)) {R : Type*} [AddCommMonoid R]
    (f : (Fin n → L) → R) :
    (∑ w : A.Word, f (A.read w ∘ g)) = ∑ w : A.Word, f (A.read w) :=
  Equiv.sum_comp (relabel A g) (fun w => f (A.read w))

theorem sum_pairs (h : Twins W a b j U) (A : Stock (Fin n) L) :
    (∑ x : A.Word, W.numerator a b j (A.read x)) =
    (X-1)^2 * ∑ x : A.Word, W.squareWeight a b j U (A.read x) := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ => word_pair h (A.read x))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,
    changed A _ (W.numerator a b j),changed A _ (W.squareWeight a b j U),mul_add] at he
  rw [← two_mul,← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) he

theorem sum_inventories (h : Twins W a b j U) (u : Fin n → Fin m) :
    (1+X)*(W.middle b j).words u - X*W.words u - (W.endBoard a b j).words u =
    (X-1)^2 * Alternant.collect (W.squareWeight a b j U) u := by
  have e := sum_pairs h (Stock.inventory u)
  unfold numerator at e
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at e
  rw [show Alternant.collect (W.squareWeight a b j U) u =
    ∑ x : (Stock.inventory u).Word,
      W.squareWeight a b j U ((Stock.inventory u).read x) from
      sum_congr (Alternant.univ_eq _ _) (fun _ _ => rfl)]
  exact e

end Board

end ModularDefect

end
end CommutingLifts
