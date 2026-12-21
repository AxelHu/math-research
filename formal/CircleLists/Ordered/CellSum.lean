import CircleLists.Ordered.CellCount

/-! Recover exact partitions of unity and local pairings from measurable support data. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z J : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable (t : Finset J) (A : J → Set Z) (h : ∀ j, MeasurableSet (A j))

theorem load_action (x : Lp ℂ 2 ρ) :
    ∀ᵐ z ∂ρ, (∑ j ∈ t, cut ρ (h j)) x z = (load t A z : ℂ) * x z := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [load,sum_empty,ContinuousLinearMap.zero_apply,Complex.ofReal_zero,zero_mul]
    exact Lp.coeFn_zero ℂ 2 ρ
  | @insert j t hj ih =>
    rw [sum_insert hj,ContinuousLinearMap.add_apply]
    filter_upwards [ih,cut_rep ρ (h j) x,
      Lp.coeFn_add (cut ρ (h j) x) ((∑ k ∈ t, cut ρ (h k)) x)] with z hz hu hv
    rw [hv,Pi.add_apply,hu,hz,load,load,sum_insert hj,Complex.ofReal_add,add_mul]
    by_cases he : z ∈ A j <;> simp [he]

theorem cut_complete (ha : ∀ᵐ z ∂ρ, load t A z = 1) :
    ∑ j ∈ t, cut ρ (h j) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [ha,load_action ρ t A h x] with z hz hd
  rw [hd,hz,Complex.ofReal_one,one_mul]
  rfl

theorem supported_form {B : Set Z} (hb : MeasurableSet B) (x y : Lp ℂ 2 ρ)
    (hy : ∀ᵐ z ∂ρ, z ∉ B → y z = 0) : ⟪y,x⟫_ℂ = ⟪y,cut ρ hb x⟫_ℂ := by
  have hh : cut ρ hb y = y := by
    apply Lp.ext
    filter_upwards [hy,cut_rep ρ hb y] with z hz he
    rw [he]
    by_cases ht : z ∈ B
    · simp [ht]
    · simp [ht,hz ht]
  rw [←ContinuousLinearMap.adjoint_inner_left,cut_self,hh]

end Average

end CircleLists.Ordered
