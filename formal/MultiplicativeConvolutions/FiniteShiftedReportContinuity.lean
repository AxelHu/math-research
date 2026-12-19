import MultiplicativeConvolutions.ReportRegularity
import MultiplicativeConvolutions.ShiftAveragedEntropyContinuity

/-! Smoothing an unbounded integer-grid report on a finite input by an
atomless independent origin makes its entropy continuous in the readout. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteShiftedReportContinuity
open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportRegularity
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.ShiftedGridBoundary
open scoped Classical
variable {W J : Type*} [Fintype W] [Nonempty W] [Fintype J]

theorem tendsto_finite_shift_entropy (ρ : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ρ j)]
    [∀ j,NoAtoms (ρ j)] (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (y : ℕ→W→J→ℝ) (Y : W→J→ℝ) (h : ∀ w,Tendsto (fun n=>y n w) atTop (𝓝 (Y w))) :
    let L (U : W→J→ℝ) (u : J→ℝ) := H p (fun w j=>⌊U w j+u j⌋)
    Tendsto (fun n=>∫ u,L (y n) u ∂Measure.pi ρ) atTop (𝓝 (∫ u,L Y u ∂Measure.pi ρ)) := by
  intro L
  have hm (U : W→J→ℝ) : Measurable (L U) := by
    apply measurable_H
    · exact fun _=>measurable_const
    · intro w
      exact measurable_pi_lambda _ fun j=>(measurable_const.add (measurable_pi_apply j)).floor
  apply tendsto_integral_of_dominated_convergence (fun _=>Real.log (Fintype.card W))
  · exact fun n=>(hm (y n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun u=>by
      have hb := report_band p hp h1 (fun w j=>⌊y n w j+u j⌋)
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
  · have hReg : ∀ᵐ u ∂Measure.pi ρ,∀ w j,∀ k : ℤ,Y w j+u j≠(k:ℝ) :=
      ae_all_iff.mpr fun w=>ae_shift_floor_regular_actual ρ (Y w)
    filter_upwards [hReg] with u hu
    have hW (w : W) : ∀ᶠ n in atTop,(fun j=>⌊y n w j+u j⌋)=(fun j=>⌊Y w j+u j⌋) :=
      ((h w).add (tendsto_const_nhds (x:=u))).eventually (floor_grid_eventually_const (hu w))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr hW] with n hn
    exact (congrArg (H p) (funext hn)).symm

end MultiplicativeConvolutions.FiniteShiftedReportContinuity
