import PeakFlat.ActualLocalPhaseClock
import PeakFlat.ActualMeshRate

/-! Changing the origin multiplies Fourier values and gauges by
the same unit phase. It preserves the peak height and, between
positive clock ticks, the exact localized edge ratios. -/
noncomputable section
namespace PeakFlat.FourierGaugeTranslation
open MeasureTheory Measure Filter Topology Finset
open PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate
  PeakFlat.PaddedPhaseGauge PeakFlat.ActualLocalPhaseClock
open scoped RealInnerProductSpace ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I K : Type*}

def translate (ν : Measure V) (c : V) : Measure V := ν.map (fun x=>x+c)

def shiftOffsets (A : I→V→L[ℝ] V) (b : I→V) (c : V) (i : I) := b i+c-A i c

def shiftGauge (ω : ℤ→K→V) (u : ℤ→K→ℂ) (c : V) (n : ℤ) (k : K) :=
    phase (ω n k) c*u n k

omit [CompleteSpace V] in
theorem fourier_translate (ν : Measure V) [IsFiniteMeasure ν] (c ξ : V) :
    fourier (translate ν c) ξ=phase ξ c*fourier ν ξ := by
  simpa only [translate,ContinuousLinearMap.id_apply,ContinuousLinearMap.adjoint_id] using
    fourier_affine ν (ContinuousLinearMap.id ℝ V) c ξ

omit [CompleteSpace V] in
theorem peak_height_translate (ν : Measure V) [IsFiniteMeasure ν] (c : V) :
    peakHeight (translate ν c)=peakHeight ν := by
  unfold peakHeight
  simp only [fourier_translate,norm_mul,phase_norm,one_mul]

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem translate_similarity_measure [Fintype I] (ν : Measure V)
    (A : I→V→L[ℝ] V) (b : I→V) (c : V) (p : I→ℝ)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i)) :
    translate ν c=∑ i,ENNReal.ofReal (p i) •
      (translate ν c).map (fun x=>A i x+shiftOffsets A b c i) := by
  let τ (x : V) := x+c
  have hτ : Measurable τ := (continuous_id.add continuous_const).measurable
  have hM (i : I) : Measurable (fun x=>A i x+b i) :=
    ((A i).continuous.add continuous_const).measurable
  have hM' (i : I) : Measurable (fun x=>A i x+shiftOffsets A b c i) :=
    ((A i).continuous.add continuous_const).measurable
  calc
    translate ν c = Measure.mapₗ τ (∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i)) := by
      rw [Measure.mapₗ_apply_of_measurable hτ,←hν]
      rfl
    _ = _ := by
      rw [_root_.map_sum]
      simp only [Measure.mapₗ_apply_of_measurable hτ,Measure.map_smul,translate]
      apply sum_congr rfl
      intro i _
      rw [Measure.map_map hτ (hM i),Measure.map_map (hM' i) hτ]
      congr 2
      funext x
      simp only [Function.comp_apply,τ,shiftOffsets,map_add]
      abel

omit [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem shift_gauge_unit (ω : ℤ→K→V) (u : ℤ→K→ℂ) (c : V)
    (hu : ∀ n k,‖u n k‖=1) :
    ∀ n k,‖shiftGauge ω u c n k‖=1 := by
  simp [shiftGauge,hu,phase_norm]

omit [CompleteSpace V] in
theorem normalized_fourier_translate (ν : Measure V) [IsFiniteMeasure ν]
    (ω : ℤ→K→V) (u : ℤ→K→ℂ) (c : V) (n : ℤ) (k : K) :
    fourier (translate ν c) (ω n k)/shiftGauge ω u c n k =
      fourier ν (ω n k)/u n k := by
  rw [fourier_translate,shiftGauge,mul_div_mul_left]
  exact norm_pos_iff.mp (by simp [phase_norm])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_offset_product (A : V→L[ℝ] V) (b c ξ : V) :
    phase ξ (b+c-A c)*phase (A.adjoint ξ) c=phase ξ c*phase ξ b := by
  unfold phase
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [inner_sub_left,inner_add_left,A.adjoint_inner_right]
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem local_positive_edge_translate (A : I→V→L[ℝ] V) (b : I→V)
    (d : I→ℕ) (R : I→Equiv.Perm K) (ω : ℤ→K→V) (u : ℤ→K→ℂ) (c : V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (n : ℤ) (k : K) (i : I) (hn : 0<n-(d i:ℤ)) :
    localPhase d R (shiftGauge ω u c) ω (shiftOffsets A b c) n (.inl k) (.inl i) =
      localPhase d R u ω b n (.inl k) (.inl i) := by
  have hn' : 0<n := by omega
  have hc₀ : phase (ω n k) c≠0 := norm_pos_iff.mp (by simp [phase_norm])
  simp only [localPhase,edgeGauge,padGauge,hn,hn',if_true,shiftGauge,shiftOffsets,←mul_assoc]
  rw [←hω,phase_offset_product,mul_assoc,mul_div_mul_left _ _ hc₀]

omit [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem anchor_offset_zero_of_fixed_point (A : I→V→L[ℝ] V) (b : I→V) (c : V) (i : I)
    (hc : A i c+b i=c) :
    shiftOffsets A b (-c) i=0 := by
  dsimp [shiftOffsets]
  rw [map_neg]
  rw [eq_sub_of_add_eq' hc]
  abel

#print axioms translate_similarity_measure
#print axioms normalized_fourier_translate
#print axioms local_positive_edge_translate
end PeakFlat.FourierGaugeTranslation
