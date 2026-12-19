import PeakFlat.Bridge.ClockLags
import PeakFlat.ProjectedDiscreteTraceClock

/-! A projected clock built from the actual discrete representation.
The arithmetic certificate is a theorem on its scalar lags. -/
noncomputable section
namespace PeakBridge
open MeasureTheory Filter Topology Finset PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw
open PeakFlat.PeakProjectionSystem PeakFlat.ProjectedDiscreteTraceClock
  PeakFlat.DiscreteClockWords PeakFlat.ClockFrequencyOrbit PeakFlat.FourierGaugeTranslation
open scoped ENNReal NNReal

attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem projected_clock_from_representation {J : ℕ}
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
    (i₀ : Fin J) (β : ℝ≥0) (hβ : β<1) (hContract : ∀ ξ : V,‖(A₀ i₀).adjoint ξ‖≤(β:ℝ)*‖ξ‖) :
    let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
    Nonempty (Clock ν A₀ b p d R r) := by
  dsimp only
  apply actual_clock_from_projected_discrete_traces W ν hθ hPeak A₀ b p hp hm hν hA₀ rep A hr hr₁
    hAR clk hOne hMul hA hK g d hg hd hGen hRep i₀ β hβ hContract
  intro c _ v _ _
  exact clock_lags_geometric rep A v
    (shiftOffsets (fun i=>rep (g i)) (fun i=>W.orthogonalProjection (b i)) (-c)) clk

end PeakBridge
