module
public import CommutingLifts.ModularDefectPairSum
public import CommutingLifts.ModularDefectQuadratic
public import CommutingLifts.ModularDefectMarkings

/-!
# Quadratic evaluation and permutation invariance of signed word counts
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


open Alternant Polynomial

def readScore (n : ℕ) (lam : Fin m → ℕ) : ((Fin n → Fin m) → ℤ) →+ ℤ where
  toFun f := extract lam (collect f)
  map_zero' := by rw [Tableau.signed_sum];simp
  map_add' f g := by
    rw [Tableau.signed_sum,Tableau.signed_sum,Tableau.signed_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [Pi.add_apply]
    split <;> simp [mul_add]

theorem readScore_apply (lam : Fin m → ℕ) (f : (Fin n → Fin m) → ℤ) :
    readScore n lam f = extract lam (collect f) := rfl

theorem read_permute (lam : Fin m → ℕ) (f : (Fin n → Fin m) → ℤ) (g : Perm (Fin n)) :
    readScore n lam (fun w => f (w ∘ g)) = readScore n lam f := by
  rw [readScore_apply,readScore_apply]
  congr 1
  funext u
  unfold collect
  have hf := changed (Stock.inventory u) g f
  exact (sum_congr (univ_eq _ _) (fun _ _ => rfl)).trans
    (hf.trans (sum_congr (univ_eq _ _) (fun _ _ => rfl)))

def witness (a b j x : Fin n) (w : Fin n → Fin m) : ℤ :=
  if w a ≤ w j ∧ w j < w b ∧ w a < w x ∧ w x ≤ w b then 1 else 0

theorem eval_square (W : ModularDefect.Board (Fin n)) (a b j : Fin n) (U : Finset (Fin n))
    (w : Fin n → Fin m) :
    (W.squareWeight a b j U w).eval 1 = ∑ x ∈ U, witness a b j x w := by
  have eval_b (r : ℕ) : (bracket r).eval 1 = r := by simp [bracket,Polynomial.eval_finsetSum]
  rw [squareWeight]
  split
  · rename_i he
    rw [eval_mul,eval_pow,eval_X,one_pow,one_mul,eval_b,between,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    simp [witness,he.1,he.2]
  · rename_i he
    rw [eval_zero]
    symm
    apply sum_eq_zero
    intro x _
    exact ite_eq_right (fun h => he ⟨h.1,h.2.1⟩)

variable (lam : Fin m → ℕ)

def defect (W : ModularDefect.Board (Fin n)) (a b j : Fin n) : ℤ[X] :=
  (1+X)*(W.middle b j).schur lam - X*W.schur lam - (W.endBoard a b j).schur lam

theorem square_factorization (h : Twins W a b j U) :
    W.defect lam a b j =
      extract lam (fun u => (X-1)^2 * collect (W.squareWeight a b j U) u) := by
  unfold defect schur
  rw [← scalar,← scalar,← subtract,← subtract]
  simp_rw [sum_inventories h]

theorem twins_eval (h : Twins W a b j U) :
    quadratic (W.defect lam a b j) = ∑ x ∈ U, readScore n lam (witness a b j x) := by
  rw [square_factorization lam h,map_extract,← map_sum,readScore_apply]
  congr 1
  funext u
  rw [quadratic_product]
  unfold collect
  rw [Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro w _
  rw [eval_square,Finset.sum_apply]

end Board

end ModularDefect

end
end CommutingLifts
