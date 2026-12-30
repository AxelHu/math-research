module
public import CommutingLifts.DoubleMarkColumnDegrees
public import Mathlib.Tactic.FinCases

/-!
# A complementary minor at one below the top degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoubleMark

open Finset
open scoped Classical

namespace Complement
open Polynomial Matrix
open OrbitalWeb.Resolvent ColumnDegrees

variable {R : Type*} [CommRing R]

/-- In a three by three pencil one right input kills the top term.
The leading row condition then isolates a single complementary minor. -/
theorem coefficient (F : ℕ → Matrix (Fin 3) (Fin 3) R) (r : ℕ)
    (hc : ∀ i, F (r+1) i 2 = 0) (hr : ∀ j, F (r+1) 2 j = 0) :
    (pencil F (r+2)).det.coeff (3*(r+2)-1) =
      (F (r+1) 0 0 * F (r+1) 1 1 - F (r+1) 0 1 * F (r+1) 1 0) * F r 2 2 := by
  let b : Fin 3 → ℕ := fun j => if j = 2 then r+1 else r+2
  have hs : (∑ j, b j) = 3*(r+2)-1 := by
    simp [Fin.sum_univ_succ, b]
    omega
  have hb : ∀ i j, (pencil F (r+2) i j).natDegree ≤ b j := by
    intro i j
    by_cases h : j = 2
    · subst j
      exact drop F _ _ _ (hc i)
    · simp only [b, ite_eq_right h]
      exact OrbitalWeb.Resolvent.degree _ _ _ _
  have h1 := entry F (r+2) (r+1) (by omega)
  have h0 := entry F (r+2) r (by omega)
  rw [← hs, determinant _ _ hb, det_fin_three]
  simp [b, h1, h0, hr]
  ring

theorem mixed_minor {I : Type*} [LinearOrder I] [Fintype I]
    (A : Matrix I I R) (U : Matrix (Fin 3) I R) (V : Matrix I (Fin 3) R) (r : ℕ)
    (hu : ∀ i j, j ≤ i → A i j = 0) (ha : A^(r+2) = 0)
    (hs : Fintype.card I < 3*(r+2)-1)
    (hc : ∀ i, (U*A^(r+1)*V) i 2 = 0) (hr : ∀ j, (U*A^(r+1)*V) 2 j = 0) :
    ((U*A^(r+1)*V) 0 0 * (U*A^(r+1)*V) 1 1 -
      (U*A^(r+1)*V) 0 1 * (U*A^(r+1)*V) 1 0) * (U*A^r*V) 2 2 = 0 := by
  rw [← coefficient (fun t => U*A^t*V) r hc hr, det_compare A U V (r+2) ha (unipotent A hu)]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_det_X_add_C_le _ _).trans_lt hs)

end Complement

end DoubleMark

end
end CommutingLifts
