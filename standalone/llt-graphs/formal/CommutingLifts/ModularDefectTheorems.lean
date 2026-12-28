module
public import CommutingLifts.ModularDefectDescents
public import CommutingLifts.ModularDefectIndegrees

/-!
# The positive modular defect and descent bound for genuine determinant coefficients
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


open Polynomial Alternant

variable {V : Type*} [LinearOrder V] [Fintype V] (W : ModularDefect.Board V)
    {lam : Fin m → ℕ}

/-- Weighted word polynomial on the entire alphabet. -/
def fillingSum (m : ℕ) : MvPolynomial (Fin m) ℤ[X] :=
  enumerate (fun w : V → Fin m => (X : ℤ[X]) ^ W.inversions w)

theorem determinant :
    schurCoeff lam (W.fillingSum m) = W.schur lam := by
  rw [fillingSum,coefficient,schur,Tableau.as_collect]

variable {h : Fin n → ℕ} {a b j : Fin n}

/-- Determinant form of the weakened local modular inequality. -/
theorem modular (hm : Monotone h) (hab : a.val+1 = b.val) (hbj : b < j)
    (ha : h a + 1 = j.val) (hb : h b = j.val) (hp : Antitone lam) :
    ∃ P : ℕ[X], (X-1)^2 * P.map (Nat.castRingHom ℤ) =
      (1+X) * schurCoeff lam ((edges h).fillingSum m) -
      X * schurCoeff lam ((edges (remove h a b)).fillingSum m) -
      schurCoeff lam ((edges (remove h b a)).fillingSum m) := by
  rw [determinant,determinant,determinant]
  exact local_positive hm hab hbj ha hb hp

/-- The actual tableau sum, with the degree at vertex j attached to label n-j
in zero-based vertex numbering. -/
def tableauSum (lam : Fin m → ℕ) (h : Fin n → ℕ) : ℤ[X] :=
  ∑ T : Tableau.SYT lam n, X ^ Tableau.statistic T (indegree h)

/-- No size or nonempty hypotheses, no auxiliary freeness or positivity input. -/
theorem descent_bound (hm : Monotone h) (hp : Antitone lam) :
    ∃ P : ℕ[X], (X-1)^2 * P.map (Nat.castRingHom ℤ) =
      tableauSum lam h - schurCoeff lam ((edges h).fillingSum m) := by
  have g := global_positive (column_shape h) hp
  rw [of_indegree hm,Tableau.word_formula _ hp] at g
  rw [determinant]
  exact g

end Board

end ModularDefect

end
end CommutingLifts
