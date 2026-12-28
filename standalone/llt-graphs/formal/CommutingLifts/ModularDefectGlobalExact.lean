module
public import CommutingLifts.ModularDefectAccumulation
public import CommutingLifts.ModularDefectLost
public import CommutingLifts.ModularDefectLocalExact

/-!
# Exact value of the global quotient and strictness for every nonhook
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

def columnCost (d : ℕ → ℕ) (J : ℕ) := total (fun t => losses d (J-(t+1))) (d J)

/-- The coefficient K of the global square, with zero-based vertices. -/
def cost (n : ℕ) (d : ℕ → ℕ) := ∑ i ∈ range (n-1), columnCost d (i+1)

variable {d : ℕ → ℕ} {J : ℕ} {h : Fin n → ℕ} {lam : Fin m → ℕ} (hp : Antitone lam)

include hp in
theorem column_value (hd : Shape n d) (hj : J+1 < n) :
    quadratic ((stage n d J).schur lam - (stage n d (J+1)).schur lam) =
      (columnCost d (J+1) : ℤ) * Tableau.square n lam := by
  rw [stage_diff hj]
  exact total_eval fun t ht => ⟨step_positive hd ht hj hp,step_value hd ht hj hp⟩

include hp in
theorem partial_value (hd : Shape n d) (hj : J ≤ n-1) :
    quadratic ((stage n d 0).schur lam - (stage n d J).schur lam) =
      ((∑ i ∈ range J, columnCost d (i+1) : ℕ) : ℤ) * Tableau.square n lam := by
  induction J with
  | zero => simp
  | succ J ih =>
    have k : J+1 < n := by omega
    rw [← sub_add_sub_cancel ((stage n d 0).schur lam) ((stage n d J).schur lam)
        ((stage n d (J+1)).schur lam),map_add,ih (by omega),column_value hp hd k,
      sum_range_succ,Nat.cast_add,add_mul]

include hp in
theorem global_value (hm : Monotone h) :
    quadratic (tableauSum lam h - schurCoeff lam ((edges h).fillingSum m)) =
      (cost n (indegree h) : ℤ) * Tableau.square n lam := by
  have g := partial_value hp (column_shape h) (J := n-1) le_rfl
  rw [stage_first,stage_last,of_indegree hm,Tableau.word_formula _ hp] at g
  rw [determinant]
  exact g

include hp in
theorem global_exact (hm : Monotone h) :
    ∃ P : ℕ[X], (X-1)^2 * P.map (Nat.castRingHom ℤ) =
      tableauSum lam h - schurCoeff lam ((edges h).fillingSum m) ∧
      P.eval 1 = cost n (indegree h) * Tableau.square n lam := by
  obtain ⟨P,hP⟩ := descent_bound hm hp
  refine ⟨P,hP,?_⟩
  have he := global_value hp hm
  rw [← hP,quadratic_product,eval_one_map] at he
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul]
  exact he

include hp in
theorem different (hm : Monotone h) (sz : ∑ i, lam i = n) :
    (tableauSum lam h ≠ schurCoeff lam ((edges h).fillingSum m)) ↔
    cost n (indegree h) ≠ 0 ∧ Tableau.Nonhook lam := by
  have hpos := descent_bound hm hp
  rw [Ne,← sub_eq_zero,← quadratic_zero hpos,global_value hp hm,
    ← Tableau.square_pos hp sz]
  simp [mul_eq_zero,Nat.pos_iff_ne_zero]

end Board

end ModularDefect

end
end CommutingLifts
