import PeakFlat.PeakProjectionClock

/-! The arithmetic/finite-group input is needed only on the reduced
frequency space. All Fourier, phase and norm bounds are then lifted
back to the original law and to its original IFS letters. -/
noncomputable section
namespace PeakFlat.ProjectedDiscreteTraceClock
open MeasureTheory Filter Topology Finset ActualFourierLaw ActualMeshRate PeakProjectionSystem PeakProjectionClock
open PeakFlat.ActualLocalPhaseClock PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.DiscreteClockWords PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockTraceInput
  PeakFlat.FourierGaugeTranslation PeakFlat.QuantitativeDiscreteTraceClock
open scoped ENNReal NNReal
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {V G I : Type*} [Group G] [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

structure Clock {K : Type*} [Fintype K] (ν : Measure V) (A : I → V →L[ℝ] V) (b : I → V)
    (p : I → ℝ) (d : I → ℕ) (R : I → Equiv.Perm K) (r : ℝ) where
  νbase : ℝ
  ω : ℤ → K → V
  u : ℤ → K → ℂ
  E : ℝ
  q : ℝ
  M : ℝ
  σ : ℝ
  D : ℕ
  base_ge : r≤νbase
  E_pos : 0<E
  q_pos : 0<q
  q_lt_one : q<1
  M_nonneg : 0≤M
  σ_pos : 0<σ
  σ_lt_one : σ<1
  D_pos : 0<D
  transition_positive : ∀ i j,0<power (kernel d R p) D i j
  gauge_unit : ∀ n k,‖u n k‖=1
  orbit : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k)
  radius : ∀ (n : ℕ) k,‖ω n k‖=νbase*r⁻¹^n
  decay : ∀ k,Tendsto (ω · k) atBot (𝓝 0)
  height : ∀ (n : ℕ) k,‖fourier ν (ω n k)/u n k-((peakHeight ν):ℂ)‖≤M*σ^(n/D)
  phase : ∀ n s e,‖localPhase d R u ω b n s e-1‖≤E*q^n.natAbs

theorem actual_clock_from_projected_discrete_traces {J : ℕ}
    (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (hPeak : peakHeight (ν.map W.orthogonalProjection)=peakHeight ν)
    (A₀ : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A₀ i x+b i))
    (hA₀ : ∀ i x,A₀ i (W.starProjection x)=W.starProjection (A₀ i x))
    (rep : G→* (W→L[ℝ] W)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hAR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (hK : ∀ k : K clk,∀ x,‖(rep k.val).adjoint x‖=‖x‖)
    (g : Fin J→G) (d : Fin J→ℕ) (hg : ∀ i,clk (g i)=d i) (hd : ∀ i,0<d i)
    (hGen : ∀ a,∃ w,wordGroup g w=a)
    (hRep : ∀ i,rep (g i)=restrictLinear W (A₀ i))
    (i₀ : Fin J) (β : ℝ≥0) (hβ : β<1) (hContract : ∀ ξ : V,‖(A₀ i₀).adjoint ξ‖≤(β:ℝ)*‖ξ‖)
    (hTrace : ∀ c : W,rep (g i₀) c+W.orthogonalProjection (b i₀)=c → ∀ v : W,r≤‖v‖ →
      (∀ k : K clk,Tendsto (fun n : ℕ=>‖fourier (ν.map W.orthogonalProjection) (omega rep A v clk n k)‖)
        atTop (𝓝 (peakHeight (ν.map W.orthogonalProjection)))) →
      tracesOfSquareSummableIntegerLags (omega rep A v clk)
        (shiftOffsets (fun i=>rep (g i)) (fun i=>W.orthogonalProjection (b i)) (-c))) :
    let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
    Nonempty (Clock ν A₀ b p d R r) := by
  dsimp only
  let μ := ν.map W.orthogonalProjection
  let b' (i : Fin J) := W.orthogonalProjection (b i)
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map W.orthogonalProjection.continuous.aemeasurable
  have hμ : μ=∑ i,ENNReal.ofReal (p i) • μ.map (fun x=>rep (g i) x+b' i) := by
    simp only [hRep]
    exact project_selfsimilar_law W ν A₀ b _ hA₀ hν
  have hC (ξ : W) : ‖(rep (g i₀)).adjoint ξ‖≤(β:ℝ)*‖ξ‖ := by
    rw [hRep i₀]
    change ‖((restrictLinear W (A₀ i₀)).adjoint ξ : V)‖≤(β:ℝ)*‖(ξ : V)‖
    rw [restrict_adjoint_coe W _ (hA₀ i₀)]
    exact hContract ξ
  have hθ' : 0<peakHeight μ := hPeak.symm ▸ hθ
  letI : @BorelSpace W
      ((inferInstance : NormedAddCommGroup W).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      inferInstance := ‹BorelSpace W›
  obtain ⟨v,u,E,q,M,σ,D,hv,hE,hq,hq₁,hM,hσ,hσ₁,hD,hPos,hu,hω,hRad,hDecay,hHeight,hPhase⟩ :=
    quantitative_clock_of_discrete_traces μ hθ' rep A hr hr₁ hAR clk hOne hMul hA
      hK g d hg hd hGen p hp hm b' hμ i₀ β hβ hC hTrace
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  let ω := omega rep A v clk
  have hω₀ (n : ℤ) (k : K clk) (i : Fin J) :
      (restrictLinear W (A₀ i)).adjoint (ω n k)=ω (n-d i) (R i k) := by
    rw [←hRep i]
    exact hω n k i
  obtain ⟨hω',hRad',hDecay',hHeight',hPhase'⟩ := local_clock_orthogonal_lift W ν A₀ b d R hA₀ u ω D
    hω₀ hRad hDecay hHeight hPhase
  refine ⟨⟨‖v‖,fun n k=>(ω n k:V),u,E,q,M,σ,D,hv,hE,hq,hq₁,hM,hσ,hσ₁,hD,hPos,hu,
    hω',hRad',hDecay',?_,hPhase'⟩⟩
  change peakHeight μ=peakHeight ν at hPeak
  simpa only [hPeak] using hHeight'

#print axioms actual_clock_from_projected_discrete_traces
end PeakFlat.ProjectedDiscreteTraceClock
