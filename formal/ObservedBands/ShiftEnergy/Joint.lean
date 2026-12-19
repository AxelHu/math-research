import ObservedBands.ShiftEnergy.Bulk

/-! Joint measurability of the actual integrand and a pointwise
bound that is independent of both variables. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric PeakFlat.LowPassSchwartz
open PeakFlat.ActualFourierLaw Finset
variable {V X Y Ω I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
  [Fintype I] {M : ℝ} {ν : Measure V} [IsFiniteMeasure ν]
  {w : I → ℝ} {ξ : Ω → I → X} {x₀ : X} {T : I → V →L[ℝ] Y}
  {F : I → X →L[ℝ] (V →L[ℝ] Y)} {a : I → Ω → ℂ} {j : Ω → Y}

omit [FiniteDimensional ℝ V] in
theorem fourier_cont (ν : Measure V) [IsFiniteMeasure ν] :
    Continuous (fourier ν) := by
  simp_rw [show fourier ν=transform ν (fun _ => 1) from funext (fourier_transform ν)]
  exact (constant_good ν).continuous

theorem joint_measurable (hξ : ∀ i, Measurable (fun t => ξ t i))
    (ha : ∀ i, Measurable (a i)) (hj : Measurable j) :
    Measurable (fun z : Ω × X =>
      ‖signal w (ξ z.1) (affineWave ν T F M x₀ j a z.1) z.2‖^2) := by
  have hf (i : I) : Continuous (fun z : X × Y =>
      fourier ν ((T i+(M^2)⁻¹ • F i (z.1-x₀)).adjoint z.2)) := by
    apply (fourier_cont ν).comp
    fun_prop
  have hp : Continuous (fun z : X × X => phase z.1 z.2) := by unfold phase; fun_prop
  apply Measurable.pow_const
  apply Measurable.norm
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (measurable_const.mul (((ha i).comp measurable_fst).mul
    ((hf i).measurable.comp (measurable_snd.prodMk (hj.comp measurable_fst))))).mul
    (hp.measurable.comp (((hξ i).comp measurable_fst).prodMk measurable_snd))

omit [BorelSpace V] [BorelSpace X] [MeasurableSpace X] [FiniteDimensional ℝ X]
    [BorelSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω] in
theorem joint_bound (ha : ∀ i t, ‖a i t‖≤1) (t : Ω) (x : X) :
    ‖signal w (ξ t) (affineWave ν T F M x₀ j a t) x‖≤
      ∑ i, |w i| *ν.real Set.univ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [norm_mul,affineWave,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [fourier_transform]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i t)).trans
    ((constant_good ν).uniform _)

end ShiftEnergy
