module
public import CommutingLifts.CumulantsMasks

/-!
# The normalized ribbon formula and change of alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Input.Rows
open Alternant Finset Polynomial Ribbon
open scoped Classical
variable {s n H : ℕ} (A : Rows s H)

def cumulant (n : ℕ) := (A.macdonald_cumulant n).choose

theorem normalization (n : ℕ) :
    A.raw n = MvPolynomial.C (C ((X-1)^s : ℤ[X])) * A.cumulant n :=
  (A.macdonald_cumulant n).choose_spec.1

/-- Each descent mask occurs as a genuine normalized LLT polynomial. -/
theorem ribbons (n : ℕ) :
    A.cumulant n = ∑ m : Mask A.height, mark m ((m.setup A.color).cumulant n) := by
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (C_ne_zero.mpr (Alternant.nonzero s)))
  rw [← normalization,raw_eq,numerator_sum,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Grid.Setting.normalization, mark, mark, map_mul,MvPolynomial.map_C,mul_left_comm]

theorem stable (n : ℕ) : dropLast QT n (A.cumulant (n+1)) = A.cumulant n := by
  rw [ribbons,ribbons,map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mark,mark,map_mul,MvPolynomial.killCompl_C,MvPolynomial.killCompl_map,
    Grid.Setting.stable]

theorem stable_schur (a : Fin n → ℕ) :
    schurCoeff (pad a) (A.cumulant (n+1)) = schurCoeff a (A.cumulant n) := by
  rw [← schur_stable,stable]

end Input.Rows

end Cumulants

end
end CommutingLifts
