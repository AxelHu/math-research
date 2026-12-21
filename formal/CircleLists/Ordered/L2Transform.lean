import CircleLists.Ordered.L2Rows

/-! Boundedness and the actual adjoint on equivalence classes, with all representatives identified. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {ρ : Measure Z} {ν : Measure W} {u : Z → W → ℂ} {g : W → ℝ} {x : Z → ℂ}

variable [SFinite ν] [IsProbabilityMeasure ρ] (hu : Majorized ν u g)

omit [SFinite ν] in
theorem row_bound (z : Z) :
    ‖row hu z‖ ≤ ‖hu.envelope.toLp g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(conj_lp (hu.rows z)).coeFn_toLp,hu.envelope.coeFn_toLp] with w hw hg
  change row hu z w = conj (u z w) at hw
  rw [hw,hg,RCLike.norm_conj]
  exact hu.bound z w

theorem linear_bound (ρ : Measure Z) [IsProbabilityMeasure ρ] (b : Lp ℂ 2 ν) :
    ‖linear hu ρ b‖ ≤ ‖hu.envelope.toLp g‖ * ‖b‖ := by
  let k := ‖hu.envelope.toLp g‖ * ‖b‖
  have hc : ‖Lp.const 2 ρ k‖ = k := by
    rw [Lp.norm_const _ _ k (by norm_num),Real.norm_of_nonneg (by unfold k; positivity),
      probReal_univ,Real.one_rpow,mul_one]
  apply le_trans _ hc.le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [response_row hu ρ b,Lp.coeFn_const 2 ρ k] with z hz he
  change ‖response hu ρ b z‖ ≤ _
  rw [hz,he]
  change ‖⟪row hu z,b⟫_ℂ‖ ≤ ‖k‖
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (row_bound hu z) (norm_nonneg _)).trans (le_abs_self k))

def operator (ρ : Measure Z) [IsProbabilityMeasure ρ] : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ :=
  (linear hu ρ).mkContinuous _ (linear_bound hu ρ)

theorem operator_rep (ρ : Measure Z) [IsProbabilityMeasure ρ] (b : Lp ℂ 2 ν) :
    operator hu ρ b =ᵐ[ρ] forward ν u b :=
  (forward_lp hu (Lp.memLp b)).coeFn_toLp

end Average

end CircleLists.Ordered
