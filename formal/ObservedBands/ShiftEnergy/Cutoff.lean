import ObservedBands.ShiftEnergy.Swap

/-! A fixed projection is controlled by its correlation integral,
without positivity of the weight. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric PeakFlat.LowPassSchwartz
open PeakFlat.ActualFourierLaw
open scoped RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure V} [IsFiniteMeasure ν]
  {κ : Measure Y} [IsProbabilityMeasure κ] {f : V → ℂ} {R : ℝ}

def closePairs (T : V →L[ℝ] Y) (R : ℝ) : Set (V × V) :=
  {z | ‖T z.1-T z.2‖≤R}

def difference (T : V →L[ℝ] Y) (R : ℝ) (z : V × V) :=
  R • (T z.1-T z.2)

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y] in
theorem adjoint_phase (T : V →L[ℝ] Y) (R : ℝ) (y : Y) (z : V × V) :
    phase (z.1-z.2) (T.adjoint (R • y))=phase (difference T R z) y := by
  rw [phase_flip]
  simp only [phase,ContinuousLinearMap.adjoint_inner_right,map_sub,
    difference,real_inner_smul_right,real_inner_comm y]

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem cutoff_set (T : V →L[ℝ] Y) (hR : 0<R) :
    {z | ‖difference T R z‖≤1}=closePairs T R⁻¹ := by
  ext z
  change ‖R • (T z.1-T z.2)‖≤1 ↔ ‖T z.1-T z.2‖≤R⁻¹
  rw [norm_smul,Real.norm_of_nonneg hR.le,←le_div_iff₀' hR,one_div]

theorem lowpass_pair (T : V →L[ℝ] Y) (hR : 0<R) (hf : Good ν f)
    (hκ : ∀ v : Y,1≤‖v‖ → (∫ y,phase v y ∂κ)=0) :
    (∫ y, ‖transform ν f (T.adjoint (R • y))‖^2 ∂κ) ≤
      (ν.prod ν).real (closePairs T R⁻¹) := by
  have hp : Measurable (difference T R) := by unfold difference; fun_prop
  have hb := weighted_cut hκ hp hf.paired
  rw [cutoff_set T hR] at hb
  let g (y : Y) := ‖transform ν f (T.adjoint (R • y))‖^2
  have hc : (↑(∫ y,g y ∂κ):ℂ) =
      ∫ z, paired f z*fourier κ (difference T R z) ∂ν.prod ν := by
    refine Eq.trans (b:=∫ y, (g y:ℂ) ∂κ) (integral_ofReal (μ:=κ) (f:=g)).symm ?_
    simp only [g,collision,adjoint_phase]
    exact weighted_swap κ hp hf.paired
  change (∫ y,g y ∂κ)≤_
  rw [← Complex.ofReal_re (∫ y,g y ∂κ),hc]
  exact (Complex.re_le_norm _).trans hb

end ShiftEnergy
