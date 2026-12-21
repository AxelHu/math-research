import CircleLists.Ordered.RowBudget

/-! From a pointwise trace cap to an integrable field of operators. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (S : ℝ → H →L[ℂ] E) (b : ℝ → ℝ)

structure Field : Prop where
  integrable : Integrable b ν
  measurable : ∀ x, AEStronglyMeasurable (fun u => S u x) ν
  bound : ∀ᵐ u ∂ν, Hilbert.HS (S u) (b u)

theorem trace_test {T : H →L[ℂ] E} {M : ℝ} (h : Hilbert.HS T M) (x : H) :
    ‖T x‖^2 ≤ M * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : Fin 1 → H := fun _ => ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i => ?_,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    simp only [v,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hu := h 1 v hv
  simp only [Fin.sum_univ_one,v,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,div_pow] at hu
  exact (div_le_iff₀ (pow_pos hp 2)).mp hu

variable {ν S b}

theorem Field.mem (f : Field ν S b) (x : H) : MemLp (fun u => S u x) 2 ν := by
  apply (memLp_two_iff_integrable_sq_norm (f.measurable x)).mpr
  apply (f.integrable.mul_const (‖x‖^2)).mono'
  · simp_rw [sq]
    exact (f.measurable x).norm.mul (f.measurable x).norm
  filter_upwards [f.bound] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact trace_test hu x

end Radial

end CircleLists.Ordered
