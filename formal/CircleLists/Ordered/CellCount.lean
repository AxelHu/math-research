import CircleLists.Ordered.SpatialCut

/-! Almost-everywhere overlap of measurable supports gives the exact squared norm charge. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z J : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable (t : Finset J) (A : J → Set Z) (h : ∀ j, MeasurableSet (A j))

def load (z : Z) := ∑ j ∈ t, (A j).indicator (fun _ => (1 : ℝ)) z

theorem load_sq (x : Lp ℂ 2 ρ) :
    ∑ j ∈ t, ‖cut ρ (h j) x‖^2 = ∫ z, load t A z * ‖x z‖^2 ∂ρ := by
  have hk (j : J) : ‖cut ρ (h j) x‖^2 = ∫ z, (A j).indicator (fun y => ‖x y‖^2) z ∂ρ := by
    rw [sq_integral]
    apply integral_congr_ae
    filter_upwards [cut_rep ρ (h j) x] with z hz
    rw [hz]
    by_cases ht : z ∈ A j <;> simp [ht]
  simp_rw [hk]
  rw [←integral_finset_sum t (fun j _ => (int_norm_sq (Lp.memLp x)).indicator (h j))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∑ j ∈ t, (A j).indicator (fun y => ‖x y‖^2) z) = load t A z * ‖x z‖^2
  rw [load,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases ht : z ∈ A j <;> simp [ht]

theorem load_le {R : ℝ} (ha : ∀ᵐ z ∂ρ, load t A z ≤ R^2) (x : Lp ℂ 2 ρ) :
    ∑ j ∈ t, ‖cut ρ (h j) x‖^2 ≤ (R*‖x‖)^2 := by
  rw [load_sq,mul_pow,sq_integral,←integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((int_norm_sq (Lp.memLp x)).const_mul _) ?_
  · refine ae_of_all _ (fun z => mul_nonneg ?_ (sq_nonneg _))
    unfold load
    apply sum_nonneg
    intro j _
    by_cases ht : z ∈ A j <;> simp [ht]
  · filter_upwards [ha] with z hz using mul_le_mul_of_nonneg_right hz (sq_nonneg _)

end Average

end CircleLists.Ordered
