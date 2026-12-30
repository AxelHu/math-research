module
public import CommutingLifts.MatroidTestsInversions
public import CommutingLifts.MatroidTestsSchur
public import CommutingLifts.MatroidTestsExpansion

/-!
# The true graded Schur coefficients of the inversion statistic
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

variable {K : Type*} [Field K] [CharZero K] (S : Slice K s d)

theorem rank_formula (u : V → Fin n) (j : ℕ) :
    (collect (F.weight D) u).coeff j = Alternant.rank (F.rep S D j) u :=
  (F.inventory_coefficient D u j).trans (F.frobenius S D j u).symm

include S in
theorem symmetric (n : ℕ) : Symmetric (F.test D n) := by
  apply Alternant.symmetric
  intro σ u
  have hy : young (σ ∘ u) = young u := by
    apply Subgroup.ext
    intro τ
    exact ⟨fun h i => σ.injective (h i),fun h i => congrArg σ (h i)⟩
  apply AddMonoidAlgebra.ext
  ext j
  rw [F.rank_formula D S, F.rank_formula D S, Alternant.rank,Alternant.rank,hy]

theorem schur_formula (a : Fin n → ℕ) (j : ℕ) :
    (schurCoeff a (F.test D n)).coeff j =
      extract a (Alternant.rank (F.rep S D j)) := by
  rw [test, Alternant.coefficient]
  refine (map_extract a _ (Polynomial.lcoeff ℤ j).toAddMonoidHom).trans ?_
  exact congrArg (extract a) (funext fun u => F.rank_formula D S u j)

end Flats

end MatroidTests

end
end CommutingLifts
