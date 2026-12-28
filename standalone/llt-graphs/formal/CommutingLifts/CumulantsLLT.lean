module
public import CommutingLifts.CumulantsFrobenius
public import CommutingLifts.CumulantsNumerator
public import CommutingLifts.CumulantsOriginal

/-!
# The shifted LLT cumulant representation in Frobenius coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open Equiv Matrix MvPolynomial ColorTable Restrictions PairTable Elimination Degree Coordinate
open scoped Classical

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}

namespace Setting

variable {L M N K : Type*} [LinearOrder L] [LinearOrder M] [LinearOrder N]
    [Fintype L] [Fintype M] [Fintype N] [Field K] (D : g.Setting s)
    (A : Stock V L) (B : Stock V M) (U : Stock V N)

open Stock Module Polynomial
attribute [local instance] ChainWeight.partType ChainWeight.cellType

/-- The coefficient at an inventory in the unnormalized Möbius sum.
For a partition of the colors the independent choices of a tableau
in each block are written as a single filling of the disjoint union.
Only original attacks retained in that block enter the exponent. -/
def alternating (u : V → L) : ℤ[X] :=
  ∑ π : Part s, Series.mu π •
    ∑ i : g.Tableau (inventory u), (Polynomial.X : ℤ[X]) ^
      (∑ t : Pairs T, if π (D.c t.val.1) (D.c t.val.2)
        then g.attacks ((inventory u).read i.val) t - D.b t else 0)

def frobPoly (K : Type*) [Field K] (N : ℕ) (u : V → L) : ℤ[X] :=
  Series.truncate N (fun d => (finrank K (Schur.fixed (D.rep d K) (young u)) : ℤ))

theorem bounded (K : Type*) [Field K] :
    ∃ N, ∀ d, N < d → Subsingleton (D.RSpace d K) :=
  System.finite_support (D.F (standard V) K) (D.w (standard V))
    (g.grade (standard V) D.c D.b D.ok)

variable [CharZero K]

theorem polynomial_formula {N : ℕ} (hn : ∀ d, N < d → Subsingleton (D.RSpace d K))
    (u : V → L) :
    (Polynomial.X-1)^s * D.frobPoly K N u = D.alternating u := by
  have he : D.alternating u = Series.numerator (D.w (inventory u)) := by
    simp only [alternating,Series.numerator,w,exponent,g.inv_eq]
  rw [he]
  apply Series.identity
  have ht (d) (hd : N < d) : (finrank K (Schur.fixed (D.rep d K) (young u)) : ℤ) = 0 := by
    have := hn d hd
    simp [Module.finrank_zero_of_subsingleton]
  intro d
  exact (congrFun (Series.reconstruct ht) d).trans (D.frobenius d u)

universe u

/-- Finite, nonnegatively graded Frobenius realization, uniformly for
every inventory on every finite alphabet. The denominator has been
cleared in the integer polynomial ring, including the one-color case. -/
theorem LLT (K : Type*) [Field K] [CharZero K] :
    ∃ N : ℕ, (∀ d, Module.Finite K (D.RSpace d K)) ∧
      (∀ d, N < d → Subsingleton (D.RSpace d K)) ∧
      ∀ (L : Type u) [LinearOrder L] [Fintype L] (v : V → L),
        (Polynomial.X-1)^s * D.frobPoly K N v = D.alternating v := by
  obtain ⟨N,hn⟩ := D.bounded K
  exact ⟨N,fun _ => inferInstance,hn,fun _ _ _ => D.polynomial_formula hn⟩

end Setting
end Grid

end Cumulants

end
end CommutingLifts
