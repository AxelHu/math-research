import PeakFlat.FourierGaugeTranslation
import Mathlib.Topology.MetricSpace.Contracting

/-! A contracting letter has an actual fixed point. Using it as
origin makes precisely that letter's translation vector vanish. -/
noncomputable section
namespace PeakFlat.ContractingAnchor
open PeakFlat.FourierGaugeTranslation
open scoped NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem affine_fixed_point_of_adjoint_contraction (A : V→L[ℝ] V) (b : V)
    (β : ℝ≥0) (hβ : β<1) (hA : ∀ ξ,‖A.adjoint ξ‖≤(β:ℝ)*‖ξ‖) :
    ∃ c : V,A c+b=c := by
  have hOp : ‖A‖≤(β:ℝ) := by
    rw [←ContinuousLinearMap.adjoint.norm_map A]
    exact A.adjoint.opNorm_le_bound β.coe_nonneg hA
  let f (x : V) := A x+b
  have h : ContractingWith β f := by
    refine ⟨hβ,LipschitzWith.of_dist_le_mul (fun x y=>?_ )⟩
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(A x+b)-(A y+b)‖≤(β:ℝ)*‖x-y‖
    rw [add_sub_add_right_eq_sub,←map_sub]
    exact (A.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  let c := ContractingWith.fixedPoint f h
  exact ⟨c,ContractingWith.fixedPoint_isFixedPt h⟩

theorem anchored_similarity_offset {I : Type*} (A : I→V→L[ℝ] V) (b : I→V) (i₀ : I)
    (β : ℝ≥0) (hβ : β<1) (hA : ∀ ξ,‖(A i₀).adjoint ξ‖≤(β:ℝ)*‖ξ‖) :
    ∃ c : V,shiftOffsets A b (-c) i₀=0 :=
  (affine_fixed_point_of_adjoint_contraction (A i₀) (b i₀) β hβ hA).imp
    (fun c hc=>anchor_offset_zero_of_fixed_point A b c i₀ hc)

#print axioms affine_fixed_point_of_adjoint_contraction
end PeakFlat.ContractingAnchor
