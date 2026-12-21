import CircleLists.Ordered.LocalScales

/-! Construct the true forward transform as a linear map on the quotient Hilbert spaces. -/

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

def response (ρ : Measure Z) [IsProbabilityMeasure ρ] (b : Lp ℂ 2 ν) : Lp ℂ 2 ρ :=
  (forward_lp (ρ:=ρ) hu (Lp.memLp b)).toLp _

omit [SFinite ν] in
def row (z : Z) : Lp ℂ 2 ν :=
  (conj_lp (hu.rows z)).toLp _

omit [SFinite ν] in
theorem row_form (z : Z) (b : Lp ℂ 2 ν) :
    ⟪row hu z,b⟫_ℂ = forward ν u b z := by
  rw [L2.inner_def,forward]
  apply integral_congr_ae
  filter_upwards [(conj_lp (hu.rows z)).coeFn_toLp] with w hw
  change row hu z w = conj (u z w) at hw
  rw [RCLike.inner_apply,hw,starRingEnd_self_apply,mul_comm]

theorem response_row (ρ : Measure Z) [IsProbabilityMeasure ρ] (b : Lp ℂ 2 ν) :
    ∀ᵐ z ∂ρ, response hu ρ b z = ⟪row hu z,b⟫_ℂ := by
  simp_rw [row_form]
  exact (forward_lp hu (Lp.memLp b)).coeFn_toLp

def linear (ρ : Measure Z) [IsProbabilityMeasure ρ] : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ρ where
  toFun := response hu ρ
  map_add' b c := by
    apply Lp.ext
    filter_upwards [response_row hu ρ (b+c),response_row hu ρ b,response_row hu ρ c,
      Lp.coeFn_add (response hu ρ b) (response hu ρ c)] with z hs hb hc he
    rw [he,Pi.add_apply,hs,hb,hc,inner_add_right]
  map_smul' a b := by
    change response hu ρ (a • b) = a • response hu ρ b
    apply Lp.ext
    filter_upwards [response_row hu ρ (a • b),response_row hu ρ b,
      Lp.coeFn_smul a (response hu ρ b)] with z hs hb he
    rw [he,Pi.smul_apply,hs,hb,inner_smul_right,smul_eq_mul]

end Average

end CircleLists.Ordered
