import CircleLists.Ordered.L2Transform

/-! Identify the true Hilbert adjoint and compute its squared norm by integration. -/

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

omit [SFinite ν] [IsProbabilityMeasure ρ] in
theorem pair_reps (a b : Lp ℂ 2 ν) :
    ⟪a,b⟫_ℂ = ∫ w, conj (a w) * b w ∂ν := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun w => (RCLike.inner_apply (a w) (b w)).trans (mul_comm _ _))

omit [SFinite ν] [IsProbabilityMeasure ρ] in
theorem sq_integral (a : Lp ℂ 2 ν) :
    ‖a‖^2 = ∫ w, ‖a w‖^2 ∂ν := by
  rw [←Hilbert.re_diag,L2.inner_def]
  apply (integral_re (L2.integrable_inner (𝕜:=ℂ) a a)).symm.trans
  exact integral_congr_ae (ae_of_all _ fun w => Hilbert.re_diag (a w))

theorem adjoint_rep (a : Lp ℂ 2 ρ) :
    ContinuousLinearMap.adjoint (operator hu ρ) a =ᵐ[ν] adjoint ρ u a := by
  have ha := (Lp.memLp a).integrable (by norm_num)
  have hd := adjoint_lp hu ha
  have he : ContinuousLinearMap.adjoint (operator hu ρ) a = hd.toLp _ := by
    apply ext_inner_right ℂ
    intro b
    rw [ContinuousLinearMap.adjoint_inner_left,pair_reps,pair_reps]
    apply Eq.trans _ ((pairing hu ha (Lp.memLp b)).trans _)
    · apply integral_congr_ae
      filter_upwards [operator_rep hu ρ b] with z hz using by rw [hz]
    · apply integral_congr_ae
      filter_upwards [hd.coeFn_toLp] with w hw using by rw [hw]
  rw [he]
  exact hd.coeFn_toLp

theorem adjoint_norm (a : Lp ℂ 2 ρ) :
    ‖ContinuousLinearMap.adjoint (operator hu ρ) a‖^2 = ∫ w, ‖adjoint ρ u a w‖^2 ∂ν := by
  rw [sq_integral]
  apply integral_congr_ae
  filter_upwards [adjoint_rep hu a] with w hw using by rw [hw]

end Average

end CircleLists.Ordered
