import MultiplicativeConvolutions.CalendarGridList
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Shifted grids avoid their cell boundaries almost surely, and the
actual floor labels are stable under sufficiently small perturbations
of the observed vector at every such shift. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftedGridBoundary

open Filter MeasureTheory Set Topology
open scoped Classical

theorem floor_eventually_const {x : ℝ} (hx : ∀ k : ℤ,x≠(k:ℝ)) :
    ∀ᶠ y in 𝓝 x,⌊y⌋=⌊x⌋ := by
  have hlo : (⌊x⌋:ℝ)<x := (Int.floor_le x).lt_of_ne (Ne.symm (hx ⌊x⌋))
  have hhi := Int.lt_floor_add_one x
  filter_upwards [Ioi_mem_nhds hlo,Iio_mem_nhds hhi] with y hy₀ hy₁
  exact Int.floor_eq_iff.mpr ⟨hy₀.le,hy₁⟩

theorem ae_shift_avoids_integer (x : ℝ) (μ : Measure ℝ) [NoAtoms μ] :
    ∀ᵐ ξ ∂μ,∀ k : ℤ,x+ξ≠(k:ℝ) := by
  rw [ae_all_iff]
  intro k
  apply ae_iff.mpr
  have he : {ξ : ℝ | ¬x+ξ≠(k:ℝ)}={(k:ℝ)-x} := by
    ext ξ
    simp only [Set.mem_setOf_eq,not_not,Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [he,measure_singleton]

theorem ae_shifted_floor_eventually_const (x : ℝ) (μ : Measure ℝ) [NoAtoms μ] :
    ∀ᵐ ξ ∂μ,∀ᶠ y in 𝓝 x,⌊y+ξ⌋=⌊x+ξ⌋ := by
  filter_upwards [ae_shift_avoids_integer x μ] with ξ hξ
  have H : Tendsto (fun y : ℝ=>y+ξ) (𝓝 x) (𝓝 (x+ξ)) :=
    (continuous_id.add continuous_const).continuousAt
  exact H.eventually (floor_eventually_const hξ)

theorem floor_grid_eventually_const {I : Type*} [Fintype I] {x : I→ℝ}
    (hx : ∀ i (k : ℤ),x i≠(k:ℝ)) :
    ∀ᶠ y in 𝓝 x, (fun i=>⌊y i⌋)=(fun i=>⌊x i⌋) := by
  have h (i : I) : ∀ᶠ y in 𝓝 x,⌊y i⌋=⌊x i⌋ :=
    (continuous_apply i).continuousAt.eventually (floor_eventually_const (hx i))
  filter_upwards [eventually_all.mpr h] with y hy
  exact funext hy

end MultiplicativeConvolutions.ShiftedGridBoundary
