import CircleLists.Ordered.OrderedOperator

/-! The exact multiplication projections of measurable cells on the pin space. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable {A : Set Z} (ha : MeasurableSet A)

def onCell (x : Lp ℂ 2 ρ) : Lp ℂ 2 ρ := ((Lp.memLp x).indicator ha).toLp _

theorem onCell_rep (x : Lp ℂ 2 ρ) :
    onCell ρ ha x =ᵐ[ρ] A.indicator x := ((Lp.memLp x).indicator ha).coeFn_toLp

def cutLinear : Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 2 ρ where
  toFun := onCell ρ ha
  map_add' x y := by
    apply Lp.ext
    filter_upwards [onCell_rep ρ ha (x+y),onCell_rep ρ ha x,onCell_rep ρ ha y,
      Lp.coeFn_add x y,Lp.coeFn_add (onCell ρ ha x) (onCell ρ ha y)] with z ht hx hy hu hv
    rw [ht,hv,Pi.add_apply,hx,hy]
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz,hu,Pi.add_apply]
    · simp [hz]
  map_smul' c x := by
    change onCell ρ ha (c • x) = c • onCell ρ ha x
    apply Lp.ext
    filter_upwards [onCell_rep ρ ha (c • x),onCell_rep ρ ha x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (onCell ρ ha x)] with z ht hx hu hv
    rw [ht,hv,Pi.smul_apply,hx]
    by_cases hz : z ∈ A <;> simp [hz,hu]

def cut : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  (cutLinear ρ ha).mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [onCell_rep ρ ha x] with z hz
    change ‖onCell ρ ha x z‖ ≤ _
    rw [hz]
    by_cases ht : z ∈ A <;> simp [ht])

theorem cut_rep (x : Lp ℂ 2 ρ) :
    cut ρ ha x =ᵐ[ρ] A.indicator x := onCell_rep ρ ha x

theorem cut_idem : cut ρ ha * cut ρ ha = cut ρ ha := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [cut_rep ρ ha (cut ρ ha x),cut_rep ρ ha x] with z hh hx
  rw [hh]
  by_cases hz : z ∈ A <;> simp [hz,hx]

theorem cut_self : ContinuousLinearMap.adjoint (cut ρ ha) = cut ρ ha := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,pair_reps,pair_reps]
  apply integral_congr_ae
  filter_upwards [cut_rep ρ ha x,cut_rep ρ ha y] with z hx hy
  rw [hx,hy]
  by_cases hz : z ∈ A <;> simp [hz]

end Average

end CircleLists.Ordered
