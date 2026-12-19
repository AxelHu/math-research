import PeakFlat.DiscreteClockPeakHeight
import PeakFlat.DiscreteClockEarlyPhase
import PeakFlat.ActualLocalizedGauge

/-! For a represented discrete clock, the only phase input in the
localized-clock construction is the periodic approximation on the
positive side. The negative side, extremizing height, and positive
timed Markov power are derived from the actual similarity data. -/
noncomputable section
namespace PeakFlat.LocalizedDiscreteClock
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz
  PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords PeakFlat.DiscreteClockPeakHeight
  PeakFlat.DiscreteClockEarlyPhase PeakFlat.ActualLocalizedGauge PeakFlat.ActualLocalPhaseClock
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
open scoped ENNReal NNReal RealInnerProductSpace

variable {G I V : Type*} [Group G] [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

def positivePeriodicEdges {K : Type*} (ω : ℤ→K→V) (b : I→V) :=
  ∃ (B : ℤ→K→I→ℂ) (L : ℕ) (C q : ℝ),
    0<L ∧ 0≤C ∧ 0<q ∧ q<1 ∧
    (∀ k i,Function.Periodic (fun n=>B n k i) (L:ℤ)) ∧
    ∀ n : ℕ,∀ k i,‖phase (ω ((n:ℤ)+1) k) (b i)-B ((n:ℤ)+1) k i‖≤C*q^n

theorem localized_clock_of_discrete_periodic_edges
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hAR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (hK : ∀ k : K clk,∀ x,‖(rep k.val).adjoint x‖=‖x‖)
    (g : I→G) (d : I→ℕ) (hg : ∀ i,clk (g i)=d i) (hd : ∀ i,0<d i)
    (hGen : ∀ a,∃ w,wordGroup g w=a)
    (p : I→ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1) (b : I→V)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i))
    (hPeriodic : ∀ v : V,r≤‖v‖ →
      (∀ k : K clk,Tendsto (fun n : ℕ=>‖fourier ν (omega rep A v clk n k)‖)
        atTop (𝓝 (peakHeight ν))) → positivePeriodicEdges (omega rep A v clk) b) :
    let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
    ∃ (v : V) (u : ℤ→K clk→ℂ) (E q : ℝ) (D : ℕ),
      r≤‖v‖ ∧ 0<E ∧ 0<q ∧ q<1 ∧ 0<D ∧
      (∀ i j,0<power (kernel d R p) D i j) ∧
      (∀ n k,‖u n k‖=1) ∧
      (∀ n k i,(rep (g i)).adjoint (omega rep A v clk n k)=
        omega rep A v clk (n-d i) (R i k)) ∧
      (∀ (n : ℕ) (k : K clk),‖omega rep A v clk n k‖=‖v‖*r⁻¹^n) ∧
      (∀ k : K clk,Tendsto (omega rep A v clk · k) atBot (𝓝 0)) ∧
      (∀ k,Tendsto (fun n : ℕ=>fourier ν (omega rep A v clk n k)/u n k)
        atTop (𝓝 ((peakHeight ν):ℂ))) ∧
      ∀ n s e,‖localPhase d R u (omega rep A v clk) b n s e-1‖≤E*q^n.natAbs := by
  dsimp only
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  haveI : Nonempty (K clk) := ⟨⟨1,hOne⟩⟩
  obtain ⟨v,hv,hPeak,hRadius,hDecay⟩ :=
    actual_discrete_clock_peak_height ν rep A hr hr₁ hAR clk hOne hMul hA hK g d hg hd hGen p hp hm b hν
  obtain ⟨D,hD,hPos⟩ := discrete_clock_transit_positive clk hOne hMul A hA d g hg hGen hd p hp
  have hω := clock_adjoint_shift rep A v clk hOne hMul hA g d hg
  obtain ⟨B,L,C,q,hL,hC,hq,hq₁,hModel,hApprox⟩ := hPeriodic v hv hPeak
  obtain ⟨C',hC',hNeg⟩ := early_discrete_edge_decay rep A v clk r hr.le hAR hK b
  let s := max r q
  have hs : 0<s := hq.trans_le (le_max_right _ _)
  have hs₁ : s<1 := max_lt hr₁ hq₁
  let T := ∑ i,d i
  have hT (i : I) : d i≤T := single_le_sum (fun j _=>Nat.zero_le (d j)) (mem_univ i)
  have hPos' : ∀ i j,0<power (kernel d R p) D i j := hPos D le_rfl
  obtain ⟨u,E,hE,hu,hHeight,hPhase⟩ := actual_localized_gauge_of_periodic_edges ν p
    (fun i=>rep (g i)) b hp hm hν d R hd (omega rep A v clk) hω (peakHeight ν) hθ hPeak
    B L hL hModel D hD hPos' T hT (add_nonneg hC hC') hs hs₁
    (fun n k i=>(hApprox n k i).trans
      (mul_le_mul (le_add_of_nonneg_right hC') (pow_le_pow_left₀ hq.le (le_max_right _ _) _) (by positivity)
        (add_nonneg hC hC')))
    (fun n k i hn=>(hNeg n k i hn).trans
      (mul_le_mul (le_add_of_nonneg_left hC) (pow_le_pow_left₀ hr.le (le_max_left _ _) _) (by positivity)
        (add_nonneg hC hC')))
  exact ⟨v,u,E,s,D,hv,hE,hs,hs₁,hD,hPos',hu,hω,hRadius,hDecay,hHeight,hPhase⟩

#print axioms localized_clock_of_discrete_periodic_edges
end PeakFlat.LocalizedDiscreteClock
