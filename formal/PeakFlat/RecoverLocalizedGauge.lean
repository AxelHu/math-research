import PeakFlat.FourierGaugeTranslation

/-! Transport an actually localized gauge back from a new origin.
Only finitely many edge ratios straddle the unit padding, so these
do not obstruct exponential localization. -/
noncomputable section
namespace PeakFlat.RecoverLocalizedGauge
open MeasureTheory Measure Filter Topology Finset
open PeakFlat.FourierGaugeTranslation PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate
  PeakFlat.ActualLocalPhaseClock PeakFlat.PaddedPhaseGauge PeakFlat.TransitMarkovKernel
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I K : Type*}

omit [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem translate_undo (ν : Measure V) (c : V) : translate (translate ν (-c)) c=ν := by
  have h (c : V) : Measurable (fun x : V=>x+c) := (continuous_id.add continuous_const).measurable
  unfold translate
  rw [Measure.map_map (h c) (h (-c))]
  simp only [Function.comp_def,neg_add_cancel_right,Measure.map_id']

omit [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem translate_offsets_undo (A : I→V→L[ℝ] V) (b : I→V) (c : V) :
    shiftOffsets A (shiftOffsets A b (-c)) c=b := by
  funext i
  dsimp [shiftOffsets]
  rw [map_neg]
  abel

omit [FiniteDimensional ℝ V] [BorelSpace V] [MeasurableSpace V] in
theorem recover_localized_edge_gauge (A : I→V→L[ℝ] V) (b : I→V) (c : V)
    (d : I→ℕ) (R : I→Equiv.Perm K) (ω : ℤ→K→V) (u : ℤ→K→ℂ)
    (hu : ∀ n k,‖u n k‖=1)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (D : ℕ) (hD : ∀ i,d i≤D) {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q≤1)
    (hNew : ∀ n s e,‖localPhase d R u ω (shiftOffsets A b (-c)) n s e-1‖≤C*q^n.natAbs)
    (hEarly : ∀ n k i,n≤0 → ‖phase (ω n k) (b i)-1‖≤C*q^n.natAbs) :
    ∃ E>0,∀ n s e,‖localPhase d R (shiftGauge ω u c) ω b n s e-1‖≤E*q^n.natAbs := by
  let E := 2/q^D+C
  have hTwo : 0<(2:ℝ)/q^D := div_pos (by norm_num) (pow_pos hq _)
  have hE : 0<E := by dsimp [E]; linarith only [hTwo,hC]
  refine ⟨E,hE,?_⟩
  intro n s e
  have hCE : C*q^n.natAbs≤E*q^n.natAbs :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hTwo.le) (pow_nonneg hq.le _)
  cases s <;> cases e
  case inl.inl k i =>
    by_cases hn : n≤0
    · change ‖edgeGauge d R (fun n k i=>phase (ω n k) (b i)) (shiftGauge ω u c) n k i-1‖≤_
      rw [edge_gauge_early_error _ _ _ _ _ _ _ hn]
      exact (hEarly n k i hn).trans hCE
    by_cases hLate : (D:ℤ)<n
    · have hN : 0<n-(d i:ℤ) := by have hk := hD i; omega
      have H := local_positive_edge_translate A (shiftOffsets A b (-c)) d R ω u c hω n k i hN
      rw [translate_offsets_undo] at H
      rw [H]
      exact (hNew n (.inl k) (.inl i)).trans hCE
    have hnD : n.natAbs≤D := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs,abs_of_pos (lt_of_not_ge hn)]
      omega
    have hPow : q^D≤q^n.natAbs := by
      nth_rw 1 [show D=n.natAbs+(D-n.natAbs) by omega]
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq₁)
    have hB : (2:ℝ)≤E*q^n.natAbs := calc
      _ = (2/q^D)*q^D := by field_simp
      _ ≤ (2/q^D)*q^n.natAbs := mul_le_mul_of_nonneg_left hPow hTwo.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (pow_nonneg hq.le _)
    have H := norm_sub_le (localPhase d R (shiftGauge ω u c) ω b n (.inl k) (.inl i)) (1:ℂ)
    rw [local_phase_norm _ _ _ _ _ (shift_gauge_unit ω u c hu),norm_one] at H
    exact (H.trans_eq (by norm_num)).trans hB
  all_goals simp only [localPhase,sub_self,norm_zero]; positivity

omit [CompleteSpace V] in
theorem recover_normalized_height (ν : Measure V) [IsFiniteMeasure ν]
    (ω : ℤ→K→V) (u : ℤ→K→ℂ) (c : V)
    (h : ∀ k,Tendsto (fun n : ℕ=>fourier (translate ν (-c)) (ω n k)/u n k)
        atTop (𝓝 ((peakHeight (translate ν (-c))):ℂ))) :
    ∀ k,Tendsto (fun n : ℕ=>fourier ν (ω n k)/shiftGauge ω u c n k)
      atTop (𝓝 ((peakHeight ν):ℂ)) := by
  intro k
  letI : IsFiniteMeasure (translate ν (-c)) := isFiniteMeasure_map _ _
  convert h k using 1
  · funext n
    simpa only [translate_undo] using normalized_fourier_translate (translate ν (-c)) ω u c n k
  · rw [peak_height_translate]

#print axioms recover_localized_edge_gauge
#print axioms recover_normalized_height
end PeakFlat.RecoverLocalizedGauge
