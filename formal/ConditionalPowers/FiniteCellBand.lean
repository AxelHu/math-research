import ConditionalPowers.StoppedCellPhase
import ConditionalPowers.OperatorDecay
import ConditionalPowers.DyadicEnergy
import ConditionalPowers.BandConvolution

/-! The actual characteristic function of a finite cell has
exactly the same modulus as its transverse kernel applied to the
bounded-scale affine tail amplitudes. -/
noncomputable section
namespace ConditionalPowers.FiniteCellBand
open MeasureTheory Set GaussianPairs ObservedGaussian BandConvolution StoppedCellPhase
  DyadicEnergy OperatorDecay
open scoped ENNReal
variable {E V Y I X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableSpace X]

omit [MeasurableSpace V] [BorelSpace V] in
theorem wave_adjoint_swap (A : Y→L[ℝ] V) (z : V) (y : Y) :
    wave z (A y)=wave (A.adjoint z) y := by
  simp only [wave,← A.adjoint_inner_left]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [MeasurableSpace X] in
theorem atomic_integral_real (p : I → ℝ) (hp : ∀ i, 0≤p i) (F : I→ℂ) :
    ∫ u, F u ∂atomic (fun i=>ENNReal.ofReal (p i)) id =
      ∑ i, (p i:ℂ)*F i := by
  rw [atomic,integral_finset_sum_measure]
  · simp only [id_eq,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp _)]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.real_smul
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- No pointwise bound or approximation is used to identify the physical
cell with the frequency integral in the proof. -/
theorem finite_cell_kernel_norm
    (p : I→ℝ) (hp : ∀ i,0≤p i) (τ : Measure X) [IsFiniteMeasure τ]
    (b : I→E) (v : I→X→E) (hv : Measurable (Function.uncurry v))
    (P U : E→L[ℝ] V) (T : E→L[ℝ] Y) (A : Y→L[ℝ] V) (B : V→L[ℝ] V)
    (hU : U=A.comp T+B.comp P) (ξ B₀ : V) {M : ℝ} (hM : M≠0) :
    ‖negChar (cellLaw (atomic (fun i=>ENNReal.ofReal (p i)) id) τ b v P U M) (M • ξ)‖ =
      ‖applyKernel p (fun (_ : Unit) i=>wave (M • A.adjoint (M⁻¹ • ξ)) (T (b i))*
          wave ξ (M • P (b i)))
        (fun i => observedTransform τ
          (fun x => (P (v i x)+M⁻¹ • U (v i x)) + M⁻¹ • B (M • P (b i)-B₀)) 1 ξ) ()‖ := by
  let κ : Measure I := atomic (fun i=>ENNReal.ofReal (p i)) id
  letI : IsFiniteMeasure κ := ⟨by
    change (∑ i, ENNReal.ofReal (p i) • Measure.dirac i) univ < ∞
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (mem_univ _),smul_eq_mul,mul_one]
    exact ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.ofReal_lt_top)⟩
  have hh : negChar (cellLaw κ τ b v P U M) (M • ξ) =
      observedTransform (cellLaw κ τ b v P U M) id 1 (M • ξ) := by
    rw [negChar_eq]
    simp only [observedTransform,Pi.one_apply,id_eq,one_mul]
  change ‖negChar (cellLaw κ τ b v P U M) (M • ξ)‖ = _
  rw [hh]
  have hb : Measurable b := measurable_of_finite b
  rw [actual_windowed_transform κ τ b v hb hv P U T A B hU ξ B₀ hM,
    norm_mul,wave_norm,one_mul]
  change ‖∫ u, _ ∂atomic (fun i=>ENNReal.ofReal (p i)) id‖ = _
  rw [atomic_integral_real p hp]
  unfold applyKernel
  have hscale : M • A.adjoint (M⁻¹ • ξ)=A.adjoint ξ := by
    rw [map_smul,smul_smul,mul_inv_cancel₀ hM,one_smul]
  rw [hscale]
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_adjoint_swap A ξ (T (b i))]
  ring

end ConditionalPowers.FiniteCellBand
