import SemifieldMarkers.TraceCharacter

namespace SemifieldMarkers.PrimeChart

open MvPolynomial Finset
open scoped BigOperators Classical

variable {f k : Type*} [Field f] [Field k] [Algebra f k]

noncomputable def traceCoeffs {a : ℕ} (tr : k →ₗ[f] f)
    (P : MvPolynomial (Fin a) k) : MvPolynomial (Fin a) f :=
  ∑ e ∈ P.support, monomial e (tr (P.coeff e))

theorem traceCoeffs_degree {a : ℕ} (tr : k →ₗ[f] f)
    (P : MvPolynomial (Fin a) k) : (traceCoeffs tr P).totalDegree ≤ P.totalDegree := by
  unfold traceCoeffs
  apply totalDegree_finsetSum_le
  intro e he
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree he)

theorem traceCoeffs_eval {a : ℕ} (tr : k →ₗ[f] f) (P : MvPolynomial (Fin a) k)
    (x : Fin a → f) :
    eval x (traceCoeffs tr P) = tr (eval (fun j => algebraMap f k (x j)) P) := by
  conv_rhs => rw [P.as_sum]
  simp only [traceCoeffs,map_sum,eval_monomial]
  apply Finset.sum_congr rfl
  intro e _
  have hprod : e.prod (fun j m => (algebraMap f k (x j))^m) =
      algebraMap f k (e.prod (fun j m => (x j)^m)) := by
    simp only [Finsupp.prod,map_prod,map_pow]
  rw [hprod,mul_comm (P.coeff e),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

noncomputable def chartMatrix {a n : ℕ}
    (L : (Fin a → f) →ₗ[f] (Fin n → k)) : Matrix (Fin n) (Fin a) k :=
  fun i j => L (Pi.single j 1) i

theorem chartMatrix_eval {a n : ℕ}
    (L : (Fin a → f) →ₗ[f] (Fin n → k)) (x : Fin a → f) :
    (chartMatrix L).mulVec (fun j => algebraMap f k (x j)) = L x := by
  classical
  have hx : (∑ j, x j • (Pi.single j 1 : Fin a → f)) = x := by
    funext j
    simp [Pi.single_apply]
  funext i
  conv_rhs => rw [← hx]
  simp only [map_sum,Finset.sum_apply,chartMatrix,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.map_smul,Pi.smul_apply,Algebra.smul_def,mul_comm]

/-- Applying the trace after a prime-coordinate linear chart gives
an actual prime-field polynomial of no greater degree, not merely
a function with unspecified algebraic degree. -/
noncomputable def traceOnPrimeChart {a n : ℕ}
    (tr : k →ₗ[f] f) (L : (Fin a → f) →ₗ[f] (Fin n → k))
    (P : MvPolynomial (Fin n) k) : MvPolynomial (Fin a) f :=
  traceCoeffs tr (TraceCharacter.affinePullback (chartMatrix L) 0 P)

theorem traceOnPrimeChart_eval {a n : ℕ}
    (tr : k →ₗ[f] f) (L : (Fin a → f) →ₗ[f] (Fin n → k))
    (P : MvPolynomial (Fin n) k) (x : Fin a → f) :
    eval x (traceOnPrimeChart tr L P) = tr (eval (L x) P) := by
  rw [traceOnPrimeChart,traceCoeffs_eval,TraceCharacter.affinePullback_eval,zero_add,chartMatrix_eval]

theorem traceOnPrimeChart_degree {a n : ℕ}
    (tr : k →ₗ[f] f) (L : (Fin a → f) →ₗ[f] (Fin n → k))
    (P : MvPolynomial (Fin n) k) :
    (traceOnPrimeChart tr L P).totalDegree ≤ P.totalDegree :=
  (traceCoeffs_degree _ _).trans (TraceCharacter.affinePullback_degree _ _ _)

end SemifieldMarkers.PrimeChart
