import CutOverlaps.PastRadius

/-! Exact dimension implies the one-copy low-surprise events
at any fixed direction of observation have vanishing mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Cells

variable {K Ω : Type*} [Fintype K] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Space K) (mx : Measurable X)
    (bounded : ∀ x, ‖X x‖ ≤ 2) {D : ℝ}

theorem rare_events {B : ℕ → Set Ω} (m : ∀ k, MeasurableSet (B k))
    (low : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ B k) :
    Tendsto (fun k => μ.real (B k)) atTop (𝓝 0) := by
  let f (k) := (B k).indicator (1:Ω → ℝ)
  have mf (k) : Integrable (f k) μ := (integrable_const (1:ℝ)).indicator (m k)
  have bounded (k) : ∀ᵐ x ∂μ, ‖f k x‖ ≤ (1:ℝ) := by
    refine ae_of_all _ fun x => ?_
    by_cases h : x ∈ B k <;> simp [f,h]
  have lim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0) := by
    filter_upwards [low] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with k hk
    simp [f,hk]
  have h := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => 0)
    (fun _ => (1:ℝ)) (fun k => (mf k).aestronglyMeasurable) (integrable_const _) bounded lim
  rw [integral_zero] at h
  exact h.congr fun k => integral_indicator_one (m k)

theorem single_tail (exactDim : Ball.Exact (μ.map X) D) {w : ℝ} (hw : w < D) :
    Tendsto (fun k : ℕ =>
      μ.real (caught (reading X k mx bounded) (stale μ (w*k)))) atTop (𝓝 0) := by
  apply rare_events μ (fun k => caught_meas _ _ (stale_known _ _ _))
  filter_upwards [surprise_lower μ X mx bounded exactDim hw] with x hx
  filter_upwards [hx] with k h
  exact not_lt.mpr h

end CutOverlaps.Dictionary.Past
