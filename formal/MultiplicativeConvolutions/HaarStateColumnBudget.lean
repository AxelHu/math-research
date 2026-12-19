import MultiplicativeConvolutions.HaarStationaryEntropyRate

/-! All slopes of a stationary physical state are simultaneously trapped
between exp(-W) and 1, including negative orientations. The resulting
state-wise additive price can therefore be integrated without losing
uniformity in entropy depth. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarStateColumnBudget
open Set MeasureTheory Filter
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ}

theorem stationary_columns (s : ∀ i,Fin (m i)→ℝ) (p : ∀ i,Fin (m i)→ℝ)
    (H : Measure (clockGroup s)) (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W) :
    ∀ᵐ v ∂normalized s p H,∀ i, |(embedState v.val i).2|≤1 ∧
       1≤(⌈Real.exp W⌉₊:ℝ)*|(embedState v.val i).2| := by
  filter_upwards [normalized_carried_by_stateSpace s p (fun _=>W) hW H] with v hv
  intro i
  have hd := stateSpace_delays s (fun _=>W) v hv i
  rw [embedded_validSlope v.val i]
  change Real.exp (-(delay s i v))≤1 ∧ 1≤(⌈Real.exp W⌉₊:ℝ)*Real.exp (-(delay s i v))
  refine ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.1),?_⟩
  calc
    1 = Real.exp (delay s i v)*Real.exp (-(delay s i v)) := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hd.2).trans (Nat.le_ceil _)) (Real.exp_pos _).le

variable {E : I→Set ℝ} {V : I→Type*} [∀ i,Fintype (V i)]
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)]
theorem statewise_to_stationary (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (s p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s)) [IsProbabilityMeasure (normalized s p H)]
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W) (t Z cost : ℝ)
    (h : ∀ c : State I,(∀ i,|(c i).2|≤1)→(∀ i,1≤(⌈Real.exp W⌉₊:ℝ)*|(c i).2|)→
      Z≤averageEntropy P C B μ g t c+cost) :
    Z≤steadyEntropy P C B μ g s p H t+cost := by
  have h₁ : ∀ᵐ v ∂normalized s p H,Z≤entropyAt P C B μ g s t v+cost := by
    filter_upwards [stationary_columns s p H W hW] with v hv
    exact h (embedState v.val) (fun i=>(hv i).1) (fun i=>(hv i).2)
  have hI := entropyAt_integrable P C B μ g s p H t
  have h₂ := integral_mono_ae (integrable_const Z) (hI.add (integrable_const cost)) h₁
  simp only [Pi.add_apply] at h₂
  rw [integral_const,probReal_univ,one_smul,integral_add hI (integrable_const cost),integral_const,probReal_univ,one_smul] at h₂
  exact h₂
end MultiplicativeConvolutions.HaarStateColumnBudget
