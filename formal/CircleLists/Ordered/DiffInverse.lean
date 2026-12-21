import CircleLists.Ordered.ComplexDeriv

/-! Operator-norm differentiation through the genuine inverse, including noncommuting increments. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

theorem inverse_derivative {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    {A : ℝ → R} {A' : R} {t : ℝ} (hA : IsUnit (A t)) (h : HasDerivAt A A' t) :
    HasDerivAt (fun r => Ring.inverse (A r))
      (-(Ring.inverse (A t) * A' * Ring.inverse (A t))) t := by
  have hi := (hasFDerivAt_ringInverse (𝕜:=ℝ) hA.unit).comp_hasDerivAt_of_eq t h rfl
  rw [ContinuousLinearMap.neg_apply,mulLeftRight_apply] at hi
  rw [Ring.inverse_of_isUnit hA]
  exact hi

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : ℝ → (i : I) → H →L[ℂ] K i) (s : Finset I)
variable (M : (i : I) → K i →L[ℂ] K i)
variable {t : ℝ}

theorem solve_diff (h : HasDerivAt (fun r => system (P r) s) (twist (P t) s M) t) :
    HasDerivAt (fun r => solve (P r) s) (-sandwich (P t) M s) t :=
  inverse_derivative (invertible (P t) s) h

theorem delta_diff (e : Finset I) [DecidableEq I]
    (h : HasDerivAt (fun r => system (P r) s) (twist (P t) s M) t)
    (k : HasDerivAt (fun r => system (P r) (s ∪ e)) (twist (P t) (s ∪ e) M) t) :
    HasDerivAt (fun r => delta (P r) s e) (changeRate (P t) s M e) t :=
  (solve_diff P s M h).sub (solve_diff P (s ∪ e) M k)

end Hilbert

end CircleLists.Ordered
