import PeakFlat.ActualNeutralClockLag
import PeakFlat.PeriodicEdgesFromTraces
import PeakFlat.DiscreteClockSpectrum

/-! Separate the arithmetic trace production from the analytic
argument. The actual zero-offset anchor generates the neutral word
and genuine square-summable nearest-integer errors; supplying only
the rationally completed traces then proves both spectrum rates. -/
noncomputable section
namespace PeakFlat.DiscreteClockTraceInput
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz PeakFlat.ActualMeshRate
  PeakFlat.ClockFrequencyOrbit PeakFlat.ActualNeutralClockLag PeakFlat.PeriodicEdgesFromTraces
  PeakFlat.LocalizedDiscreteClock PeakFlat.DiscreteClockWords PeakFlat.DiscreteClockSpectrum
  PeakFlat.RenewalWordSummability PeakFlat.ActualSpectrumUpperRate PeakFlat.NormalizedLowerSpectrum
  PeakFlat.CoverExponent
open scoped NNReal ENNReal RealInnerProductSpace Pointwise
variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [CompleteSpace V]

def tracesOfSquareSummableIntegerLags {K I : Type*} (ω : ℤ→K→V) (b : I→V) : Prop :=
  ∀ L : ℕ,0<L →
    (∀ k i,Summable (fun n : ℕ=>|phaseLag ω b L k i n-(round (phaseLag ω b L k i n):ℝ)|^2)) →
    ∃ q : ℝ,0<q ∧ q<1 ∧ ∀ k i,∃ (D : ℕ) (C : ℝ) (trace : ℕ→ℝ),0<D ∧ 0≤C ∧
      (∀ n,∃ u : ℤ,trace n=(u:ℝ)/(D:ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,|phaseLag ω b L k i n-trace n|≤C*q^n

omit [Nontrivial V] in
theorem genuine_periodic_edges_of_discrete_trace_input {I : Type*} [Fintype I]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (rep : G→* (V→L[ℝ] V)) (A : G) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (g : I→G) (d : I→ℕ) (hg : ∀ i,clk (g i)=d i)
    (p : I→ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1) (b : I→V)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i))
    (i₀ : I) (hd₀ : 0<d i₀) (hb₀ : b i₀=0) (v : V)
    {θ : ℝ} (hθ : 0<θ) (hPeak : ∀ k : K clk,
      Tendsto (fun n : ℕ=>‖fourier ν (omega rep A v clk n k)‖) atTop (𝓝 θ))
    (hTrace : tracesOfSquareSummableIntegerLags (omega rep A v clk) b) :
    positivePeriodicEdges (omega rep A v clk) b := by
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  let ω := omega rep A v clk
  obtain ⟨w,hW,hState,hPhase⟩ := central_neutral_clock_word clk hOne hMul A hA
    g d hg i₀ hd₀ (fun n k i=>phase (ω n k) (b i))
    (fun n k=>by change phase (ω n k) (b i₀)=1; rw [hb₀]; simp [phase])
  have hSq (k : K clk) (i : I) :
      Summable (fun n : ℕ=>‖PeakFlat.PhaseIntegerDistance.phase
        (-phaseLag ω b (wordDuration d w) k i n)-1‖^2) := by
    have hω := clock_adjoint_shift rep A v clk hOne hMul hA g d hg
    have H := square_summable_genuine_neutral_lags ν p (fun i=>rep (g i)) b hp hm hν d clk R ω
      hω hθ hPeak w hState hPhase k i
    have he (n : ℕ) : -phaseLag ω b (wordDuration d w) k i n=
        inner ℝ (b i) (ω ((n:ℤ)+wordDuration d w) k)-inner ℝ (b i) (ω n k) := by
      simp only [phaseLag,neg_sub]
    simpa only [he] using H
  have hLattice (k : K clk) (i : I) :
      Summable (fun n : ℕ=>|phaseLag ω b (wordDuration d w) k i n-
        (round (phaseLag ω b (wordDuration d w) k i n):ℝ)|^2) := by
    let f := phaseLag ω b (wordDuration d w) k i
    apply PeakFlat.PhaseIntegerDistance.nearest_integer_square_summable f
    convert hSq k i using 1
    funext n
    have H := PeakFlat.CompletedTraceGauge.phase_dist_eq (f n) 0
    have H' := PeakFlat.CompletedTraceGauge.phase_dist_eq 0 (f n)
    rw [dist_comm] at H'
    simp only [PeakFlat.PhaseIntegerDistance.phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      sub_zero,zero_sub] at H H'
    exact congrArg (·^2) (H.symm.trans H')
  obtain ⟨q,hq,hq₁,hT⟩ := hTrace (wordDuration d w) hW hLattice
  exact actual_periodic_edges_of_trace_certificates ω b (wordDuration d w) hW hq hq₁ hSq hT

#print axioms genuine_periodic_edges_of_discrete_trace_input
end PeakFlat.DiscreteClockTraceInput
