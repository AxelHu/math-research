module
public import CommutingLifts.MatroidTestsZero
public import CommutingLifts.MatroidTestsMatroid

/-!
# The Schur-positive Tutte transform and rank-preserving weak comparison, in all ranks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Grid Restrictions Polynomial Alternant

variable {s d : ℕ} {V C T : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    {g : Grid V C T} (D : g.Setting s)

namespace Graphic

variable (A B : Graphic s d)

/-- No rank positivity, linear-representation or alphabet-size hypothesis.
The raw flat sum uses the actual restricted LLT products. -/
theorem positivity (n : ℕ) :
    A.family.raw D n = MvPolynomial.C ((X-1)^d : ℤ[X]) * A.psi D n ∧
      Symmetric (A.psi D n) ∧ Positive (Fintype.card V) (A.psi D n) := by
  rw [A.psi_eq D]
  cases d with
  | zero => exact ⟨A.family.raw_eq D n, A.family.symmetric_zero D n, A.family.positive_zero D n⟩
  | succ d => exact A.family.positivity D (Nat.succ_pos _) n

/-- The hypothesis is ordinary basis containment on the common ground set. -/
theorem weak_order (h : ∀ I, B.M.IsBase I → A.M.IsBase I) (n : ℕ) :
    Positive (Fintype.card V) (A.psi D n - B.psi D n) := by
  rw [A.psi_eq D,B.psi_eq D]
  cases d with
  | zero => exact A.family.difference_zero D B.family n
  | succ d => exact A.family.weak_order D B.family (Nat.succ_pos _) (A.stronger B h) n

end Graphic

end MatroidTests

end
end CommutingLifts
