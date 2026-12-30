module

public import PriceTrunc.Local

/-!
# Moving an outgoing index to the input

The outgoing index is placed on the same side as the old input
indices. No entry is conjugated. The square root factor compensates
for a normalized maximally entangled pair on that wire.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Module Real Finset

variable {ι κ ο : Type*} [Fintype ι] [Fintype κ] [Fintype ο]

/-- An input index i may already include all incoming wires. -/
def bend (F : Register ι →L[ℂ] Register (κ × ο)) :
    Register (ι × ο) →L[ℂ] Register κ :=
  ((EuclideanSpace.basisFun (ι × ο) ℂ).toBasis.constr ℂ fun ij =>
    (√(Fintype.card ο : ℝ) : ℂ) • column (F (EuclideanSpace.basisFun ι ℂ ij.1)) ij.2
    ).toContinuousLinearMap

theorem bend_column (F : Register ι →L[ℂ] Register (κ × ο)) (ij : ι × ο) :
    bend F (EuclideanSpace.basisFun (ι × ο) ℂ ij) =
      (√(Fintype.card ο : ℝ) : ℂ) • column (F (EuclideanSpace.basisFun ι ℂ ij.1)) ij.2 := by
  let e := EuclideanSpace.basisFun (ι × ο) ℂ
  let f : ι × ο → Register κ := fun ij =>
    (√(Fintype.card ο : ℝ) : ℂ) • column (F (EuclideanSpace.basisFun ι ℂ ij.1)) ij.2
  change (e.toBasis.constr ℂ f) (e ij) = f ij
  simpa only [OrthonormalBasis.coe_toBasis] using e.toBasis.constr_basis ℂ f ij

theorem bend_entry (F : Register ι →L[ℂ] Register (κ × ο)) (i : ι) (j : ο) (k : κ) :
    (bend F (EuclideanSpace.basisFun (ι × ο) ℂ (i,j))).ofLp k =
      (√(Fintype.card ο : ℝ) : ℂ) * (F (EuclideanSpace.basisFun ι ℂ i)).ofLp (k,j) := by
  rw [bend_column]
  rfl

theorem sum_columns_sq (v : Register (κ × ο)) :
    ∑ j, ‖column v j‖^2 = ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq v,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun j _ => EuclideanSpace.norm_sq_eq (column v j)

/-- The new squared Hilbert–Schmidt norm is exactly the old one
times the dimension of the outgoing register. -/
theorem hsSq_bend (F : Register ι →L[ℂ] Register (κ × ο)) :
    hsSq (bend F) = Fintype.card ο * hsSq F := by
  rw [hsSq,Fintype.sum_prod_type,hsSq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [bend_column,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [← mul_sum,sum_columns_sq]

theorem hsSq_bend_le (F : Register ι →L[ℂ] Register (κ × ο)) (hF : ‖F‖ ≤ 1) :
    hsSq (bend F) ≤ (Fintype.card ο : ℝ) * Fintype.card ι := by
  rw [hsSq_bend]
  exact mul_le_mul_of_nonneg_left (hsSq_le_card F hF) (Nat.cast_nonneg _)

theorem hsSq_bend_wire_le {ν : Type*} [Fintype ν]
    (F : Register (ι × ν) →L[ℂ] Register (κ × ο)) (hF : ‖F‖ ≤ 1) :
    hsSq (bend F) ≤ (Fintype.card ο : ℝ) * Fintype.card ν * Fintype.card ι := by
  have he := hsSq_bend_le F hF
  rw [Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card ι : ℝ),← mul_assoc] at he
  exact he

end PhasePrices.Truncation
