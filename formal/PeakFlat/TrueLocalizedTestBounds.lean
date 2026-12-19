import PeakFlat.TruePhaseTestLimit
import PeakFlat.IndependentBlockMean
import PeakFlat.ClockPathTestBounds

/-! Both Riesz test signs for the actual convolution power. Given the
two explicit clock-width inequalities, no probabilistic input is
assumed: the conditioning is computed on genuine independent
finite paths and then identified with the true Fourier integrals. -/
noncomputable section
namespace PeakFlat.TrueLocalizedTestBounds
open MeasureTheory Filter Topology Finset
open PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.ActualLocalPhaseClock PeakFlat.TransitMarkovKernel PeakFlat.PaddedPhaseGauge
  PeakFlat.LocalClockTailError PeakFlat.IndependentBlockMean PeakFlat.TruePhaseTestLimit
  PeakFlat.SynchronousClockPaths PeakFlat.IndependentSignedTests PeakFlat.ClockPathTestBounds
  PeakFlat.BlockExpectation PeakFlat.FiniteClockPaths PeakFlat.PhaseTestTail
  PeakFlat.ConvolutionEntropy
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem true_localized_phase_test_moments
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (m r n : ℕ)
    {C q θ ε : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1) (hθ : 0≤θ) (hθ₁ : θ≤1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (hRow : ∀ s,‖singleComplexMean (prob d p) (next d R)
      (fun t=>localPhase d R u ω b ((2*r+1:ℕ)-(t:ℤ))) 0 (stride r) s-(θ:ℂ)‖≤ε)
    (hRowErr : (m:ℝ)*ε≤θ^m/4)
    (hTailErr : (m:ℝ)*C*(2*(q^(2*r+2)/(1-q)))≤θ^m/12) :
    let ξ (j : ℕ) := ω (center r j) k
    let g (j : Fin n) := padGauge u (center r j) k
    let Y := phaseReading ξ g m
    (1+θ^m/4)^n≤(∫ x,phaseTest Y (1/2) x ∂(convolutionPower ν m)) ∧
    (∫ x,phaseTest Y (-θ^m/8) x ∂(convolutionPower ν m))≤(1-(θ^m)^2/16)^n := by
  intro ξ g Y
  let P := prob (K:=K) d p
  let N := next d R
  let a := localPhase d R u ω b
  let L (j t : ℕ) := a ((center r j:ℤ)-t)
  let s₀ : State K d := Sum.inl k
  let s : Fin m→State K d := fun _=>s₀
  have hP : ∀ x e,0≤P x e := labeled_nonnegative d p hp
  have hP₁ : ∀ x,∑ e,P x e=1 := labeled_row d p hm
  have ha (j : ℤ) (x : State K d) (e : I⊕Unit) : ‖a j x e‖=1 :=
    local_phase_norm d R u ω b hu j x e
  have hL (j t : ℕ) (x : Fin m→State K d) (e : Fin m→I⊕Unit) :
      ‖jointL (L j) t x e‖=1 := jointL_norm (L j) (fun i y g=>ha _ y g) _ _ _
  have hMean (j : ℕ) (x : Fin m→State K d) :
      3*θ^m/4≤∑ w : Fin (stride r)→Fin m→I⊕Unit,
        weight (jointP P) (jointNext N) (stride r) x w*
          (pathProduct (jointNext N) (jointL (L j)) (j*stride r) (stride r) x w).re := by
    apply joint_block_conditional_mean P N (L j) hP hP₁ (fun t y e=>ha _ y e) _ _ _ _ hθ hθ₁ _ hRowErr
    intro z
    have E := central_row_translation P N a r j z
    simpa only [L,E] using hRow z
  have hT (T : ℕ) :
      (1+θ^m/4)^n≤jointTestMoment P N (fun j : Fin n=>L j) m (horizon (stride r) T n) s₀ (1/2) ∧
      jointTestMoment P N (fun j : Fin n=>L j) m (horizon (stride r) T n) s₀ (-θ^m/8)≤(1-(θ^m)^2/16)^n := by
    have hO := whole_path_test_moments (jointP P) (jointNext N) (jointP_nonneg P hP) (jointP_sum_one P hP₁)
      (stride r) T (fun j=>jointL (L j)) hL (pow_nonneg hθ _) (pow_le_one₀ hθ hθ₁) n s hMean
      (fun j w=> (clipped_joint_path_error N a ha hC hq hq₁ hLoc r m j _ s w).trans hTailErr)
    rw [jointTestMoment_sync,jointTestMoment_sync]
    exact hO
  have hW : Tendsto (fun T : ℕ=>horizon (stride r) T n) atTop atTop := by
    simp only [horizon_length]
    exact tendsto_add_atTop_nat _
  have hLimit (α : ℝ) := (true_independent_phase_test_limit (q:=n) (fun j=>(center r j:ℤ))
    p A b ν hp hm hν d R hd ω hω hDecay u hu k m α).comp hW
  exact ⟨ge_of_tendsto (hLimit (1/2)) (Eventually.of_forall (fun T=>(hT T).1)),
    le_of_tendsto (hLimit (-θ^m/8)) (Eventually.of_forall (fun T=>(hT T).2))⟩

#print axioms true_localized_phase_test_moments
end PeakFlat.TrueLocalizedTestBounds
