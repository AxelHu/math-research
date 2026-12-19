import PeakFlat.PeakProjectionSystem
import PeakFlat.QuantitativeDiscreteTraceClock

/-! A reduced clock is a clock for the original measure, not a
claim that dimension is preserved by projecting the measure. -/
noncomputable section
namespace PeakFlat.PeakProjectionClock
open MeasureTheory Filter Topology ActualFourierLaw ActualMeshRate PeakProjectionMeasure PeakProjectionSystem
open PeakFlat.ActualLocalPhaseClock PeakFlat.TransitMarkovKernel PeakFlat.LowPassSchwartz
open PeakFlat.PaddedPhaseGauge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem completeSubmodule (W : Submodule ℝ V) :
    @CompleteSpace W ((inferInstance : NormedAddCommGroup W).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace) :=
  W.complete_of_finiteDimensional.completeSpace_coe

attribute [local instance] completeSubmodule

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrict_adjoint_coe (W : Submodule ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x,A (W.starProjection x)=W.starProjection (A x)) (u : W) :
    (↑((restrictLinear W A).adjoint u) : V)=A.adjoint (u : V) := by
  refine ext_inner_right ℝ fun x=>?_
  let B := restrictLinear W A
  let y := B.adjoint u
  have hproj (z : W) (t : V) : inner ℝ (z : V) t=inner ℝ z (W.orthogonalProjection t) := by
    have hz : W.starProjection (z : V)=z := Submodule.starProjection_eq_self_iff.mpr z.2
    calc
      _ = inner ℝ (W.starProjection (z : V)) t := by rw [hz]
      _ = inner ℝ (z : V) (W.starProjection t) := W.inner_starProjection_left_eq_right _ _
      _ = _ := by rw [Submodule.starProjection_apply]; rfl
  calc
    inner ℝ (y : V) x = inner ℝ y (W.orthogonalProjection x) := hproj y x
    _ = inner ℝ u (B (W.orthogonalProjection x)) := B.adjoint_inner_left _ _
    _ = inner ℝ u (W.orthogonalProjection (A x)) := by
      rw [show B=restrictLinear W A from rfl,restrictLinear_commutes W A hA]
    _ = inner ℝ (u : V) (A x) := (hproj u (A x)).symm
    _ = inner ℝ (A.adjoint (u : V)) x := (A.adjoint_inner_left _ _).symm

omit [MeasurableSpace V] [BorelSpace V] in
theorem phase_orthogonal_inclusion (W : Submodule ℝ V) (u : W) (x : V) :
    phase (u : V) x = phase u (W.orthogonalProjection x) := by
  have hP : W.starProjection (u : V)=u := Submodule.starProjection_eq_self_iff.mpr u.2
  unfold phase
  rw [show inner ℝ (W.orthogonalProjection x) u=inner ℝ (W.starProjection x) (u : V) from by
    rw [Submodule.starProjection_apply]; rfl, W.inner_starProjection_left_eq_right,hP]

omit [MeasurableSpace V] [BorelSpace V] in
theorem local_phase_orthogonal_inclusion (W : Submodule ℝ V) {I K : Type*}
    (d : I → ℕ) (R : I → Equiv.Perm K) (u : ℤ → K → ℂ) (ω : ℤ → K → W)
    (b : I → V) (n : ℤ) (s : State K d) (e : I⊕Unit) :
    localPhase d R u (fun n k => (ω n k : V)) b n s e =
      localPhase d R u ω (fun i=>W.orthogonalProjection (b i)) n s e := by
  cases s <;> cases e <;> simp only [localPhase,edgeGauge,phase_orthogonal_inclusion]

theorem local_clock_orthogonal_lift (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W]
    {I K : Type*} (ν : Measure V)
    (A : I → V →L[ℝ] V) (b : I → V) (d : I → ℕ) (R : I → Equiv.Perm K)
    (hA : ∀ i x,A i (W.starProjection x)=W.starProjection (A i x))
    (u : ℤ → K → ℂ) (ω : ℤ → K → W) {r v θ E q M σ : ℝ} (D : ℕ)
    (hω : ∀ n k i,(restrictLinear W (A i)).adjoint (ω n k)=ω (n-d i) (R i k))
    (hRad : ∀ (n : ℕ) k,‖ω n k‖=v*r⁻¹^n)
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (hHeight : ∀ (n : ℕ) k,‖fourier (ν.map W.orthogonalProjection) (ω n k)/u n k-(θ:ℂ)‖≤M*σ^(n/D))
    (hPhase : ∀ n s e,‖localPhase d R u ω (fun i=>W.orthogonalProjection (b i)) n s e-1‖≤E*q^n.natAbs) :
    let ω' (n : ℤ) (k : K) : V := ω n k
    (∀ n k i,(A i).adjoint (ω' n k)=ω' (n-d i) (R i k)) ∧
    (∀ (n : ℕ) k,‖ω' n k‖=v*r⁻¹^n) ∧
    (∀ k,Tendsto (ω' · k) atBot (𝓝 0)) ∧
    (∀ (n : ℕ) k,‖fourier ν (ω' n k)/u n k-(θ:ℂ)‖≤M*σ^(n/D)) ∧
    (∀ n s e,‖localPhase d R u ω' b n s e-1‖≤E*q^n.natAbs) := by
  dsimp only
  refine ⟨?_,hRad,?_,?_,?_⟩
  · intro n k i
    rw [←restrict_adjoint_coe W (A i) (hA i),hω]
  · intro k
    have H := (continuous_subtype_val.tendsto (0:W)).comp (hDecay k)
    exact H
  · intro n k
    rw [←fourier_orthogonalProjection W ν]
    exact hHeight n k
  · intro n s e
    rw [local_phase_orthogonal_inclusion W d R u ω b]
    exact hPhase n s e

#print axioms local_clock_orthogonal_lift
end PeakFlat.PeakProjectionClock
