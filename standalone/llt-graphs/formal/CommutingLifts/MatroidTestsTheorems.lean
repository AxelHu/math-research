module
public import CommutingLifts.MatroidTestsProducts
public import CommutingLifts.MatroidTestsReadout

/-!
# Universal Schur positivity and comparison for flat families
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid Stock Polynomial Alternant
universe p

namespace Flats

variable {s d n : ℕ} {V C T L : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [LinearOrder L] {g : Grid V C T} (D : g.Setting s)
    {P : Type p} [SemilatticeInf P] [OrderTop P] [Fintype P] (F : Flats s d P)


variable {Q : Type p} [SemilatticeInf Q] [OrderTop Q] [Fintype Q]
    (G : Flats s d Q)

/-- Both the filling polynomial and the normalization of the LLT product
sum, with a positive coefficient polynomial for every shape. -/
theorem positivity (hd : 0 < d) (n : ℕ) :
    F.raw D n = MvPolynomial.C ((X-1)^d : ℤ[X]) * F.test D n ∧
    Symmetric (F.test D n) ∧
    Positive (Fintype.card V) (F.test D n) := by
  obtain ⟨S⟩ := Slice.exists_slice ℚ s hd
  have hs := F.symmetric D S n
  refine ⟨F.raw_eq D n, hs, MatroidTests.positive (F.weight D) hs ?_⟩
  intro a ha j
  change 0 ≤ (schurCoeff a (F.test D n)).coeff j
  rw [F.schur_formula D S]
  exact Alternant.schur _ ha

/-- Universal comparison in the original q grading. -/
theorem weak_order (hd : 0 < d) (h : F.Stronger G) (n : ℕ) :
    Positive (Fintype.card V) (F.test D n - G.test D n) := by
  obtain ⟨S⟩ := Slice.exists_slice ℚ s hd
  apply positive_sub (F.weight D) (G.weight D) (F.symmetric D S n) (G.symmetric D S n)
  intro a ha j
  change (schurCoeff a (G.test D n)).coeff j ≤ (schurCoeff a (F.test D n)).coeff j
  rw [F.schur_formula D S, G.schur_formula D S]
  exact F.schur_le S D G ha h j

end Flats

end MatroidTests

end
end CommutingLifts
