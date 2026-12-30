module
public import CommutingLifts.BicumulantsPeriodic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A polynomial theorem on arbitrary Ferrers shapes with two unrelated colorings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open AddMonoidAlgebra Restrictions

/-- The full denominator of the strengthened cumulant. -/
def denominator {h v : ℕ} (d : Fin h → ℕ) (e : Fin v → ℕ) : Bivar :=
  (∏ i, (single (d i,0) 1 - 1)) * ∏ j, (single (0,e j) 1 - 1)

namespace Wedge

theorem factors {h v s} (W : Wedge h v s) (d e hd he) :
    (∏ i, (W.periods d e hd he).factor i) = denominator d e := by
  rw [← Equiv.prod_comp W.equiv, Fintype.prod_sum_type,denominator]
  simp only [Scale.factor,Scale.step_axis,periods,Equiv.symm_apply_apply,
    Sum.isLeft_inl,Sum.isLeft_inr,Sum.elim_inl,Sum.elim_inr]
  simp

end Wedge

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable {I : Type*} [Field K] [Fintype I] [Fintype B] (T : Filtered B I K)

/-- Only the scalar, finite-dimensional apolar minors are inputs.
All parameter-ring statements, changes of basis, packet rotations and
acyclicity assertions have been discharged. -/
theorem from_minors [CharZero K] [IsAlgClosed K] (J : S.Minors T)
    (d : Fin h → ℕ) (e : Fin v → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hc : Wedge.allowed S.horizontal S.height d)
    (hr : Wedge.allowed S.vertical S.width e) :
    ∃ Q : Bivar, (∀ m, 0 ≤ Q.coeff m) ∧
      denominator d e * Q = Wedge.alternating (S.degree T J) := by
  let W : Wedge h v (h+v) := ⟨finSumFinEquiv⟩
  let A := W.periods d e hd he
  have hz (i : Fin (h+v)) : ∃ z : K, IsPrimitiveRoot z (A.order i) := by
    have : NeZero (A.order i) := ⟨(A.pos i).ne'⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (A.order i)
  choose ζ hζ using hz
  obtain ⟨u,w,hu,hw,hp⟩ := S.periodic T J W d e hd he hc hr ζ hζ
  rw [← W.factors d e hd he]
  exact S.positive T J W (S.subst W u w) A ζ (S.generic T J W u w hu hw)
    (S.cuts T J W u w hu hw) hp

end Painted

end Bicumulants

end
end CommutingLifts
