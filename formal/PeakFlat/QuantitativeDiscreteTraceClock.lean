import PeakFlat.DiscreteClockTraceInput
import PeakFlat.RecoverLocalizedGauge
import PeakFlat.ContractingAnchor
import PeakFlat.QuantitativeLocalizedGauge

/-! Construct the full physical localized clock in the original
coordinates from trace certificates in a coordinate system anchored
at an actual letter fixed point. There is no assumption that the
barycenter is a fixed point of any of the original letters. -/
noncomputable section
namespace PeakFlat.QuantitativeDiscreteTraceClock
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualMeshRate PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz
  PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords PeakFlat.DiscreteClockPeakHeight
  PeakFlat.DiscreteClockEarlyPhase PeakFlat.ActualLocalizedGauge PeakFlat.ActualLocalPhaseClock
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers PeakFlat.DiscreteClockTraceInput
  PeakFlat.FourierGaugeTranslation PeakFlat.RecoverLocalizedGauge PeakFlat.ContractingAnchor
  PeakFlat.QuantitativeLocalizedGauge
open scoped ENNReal NNReal RealInnerProductSpace

variable {G I V : Type*} [Group G] [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem quantitative_clock_of_discrete_traces
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hAR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (hK : ∀ k : K clk,∀ x,‖(rep k.val).adjoint x‖=‖x‖)
    (g : I→G) (d : I→ℕ) (hg : ∀ i,clk (g i)=d i) (hd : ∀ i,0<d i)
    (hGen : ∀ a,∃ w,wordGroup g w=a)
    (p : I→ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1) (b : I→V)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i))
    (i₀ : I) (β : ℝ≥0) (hβ : β<1) (hContract : ∀ ξ,‖(rep (g i₀)).adjoint ξ‖≤(β:ℝ)*‖ξ‖)
    (hTrace : ∀ c : V,rep (g i₀) c+b i₀=c → ∀ v : V,r≤‖v‖ →
      (∀ k : K clk,Tendsto (fun n : ℕ=>‖fourier ν (omega rep A v clk n k)‖)
        atTop (𝓝 (peakHeight ν))) →
      tracesOfSquareSummableIntegerLags (omega rep A v clk)
        (shiftOffsets (fun i=>rep (g i)) b (-c))) :
    let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
    ∃ (v : V) (u : ℤ→K clk→ℂ) (E q M σ : ℝ) (D : ℕ),
      r≤‖v‖ ∧ 0<E ∧ 0<q ∧ q<1 ∧ 0≤M ∧ 0<σ ∧ σ<1 ∧ 0<D ∧
      (∀ i j,0<power (kernel d R p) D i j) ∧
      (∀ n k,‖u n k‖=1) ∧
      (∀ n k i,(rep (g i)).adjoint (omega rep A v clk n k)=
        omega rep A v clk (n-d i) (R i k)) ∧
      (∀ (n : ℕ) (k : K clk),‖omega rep A v clk n k‖=‖v‖*r⁻¹^n) ∧
      (∀ k : K clk,Tendsto (omega rep A v clk · k) atBot (𝓝 0)) ∧
      (∀ (n : ℕ) k,‖fourier ν (omega rep A v clk n k)/u n k-((peakHeight ν):ℂ)‖≤M*σ^(n/D)) ∧
      ∀ n s e,‖localPhase d R u (omega rep A v clk) b n s e-1‖≤E*q^n.natAbs := by
  dsimp only
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  haveI : Nonempty (K clk) := ⟨⟨1,hOne⟩⟩
  obtain ⟨v,hv,hPeak,hRadius,hDecay⟩ :=
    actual_discrete_clock_peak_height ν rep A hr hr₁ hAR clk hOne hMul hA hK g d hg hd hGen p hp hm b hν
  obtain ⟨D,hD,hPos⟩ := discrete_clock_transit_positive clk hOne hMul A hA d g hg hGen hd p hp
  have hω := clock_adjoint_shift rep A v clk hOne hMul hA g d hg
  let Lmap := fun i=>rep (g i)
  obtain ⟨c,hc⟩ := affine_fixed_point_of_adjoint_contraction (Lmap i₀) (b i₀) β hβ hContract
  let μ := translate ν (-c)
  let b' := shiftOffsets Lmap b (-c)
  let ω := omega rep A v clk
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map
    ((continuous_id.add continuous_const).measurable.aemeasurable)
  have hμ : μ=∑ i,ENNReal.ofReal (p i) • μ.map (fun x=>Lmap i x+b' i) :=
    translate_similarity_measure ν Lmap b (-c) p hν
  have hPeak' (k : K clk) : Tendsto (fun n : ℕ=>‖fourier μ (ω n k)‖) atTop (𝓝 (peakHeight ν)) := by
    simpa only [μ,ω,fourier_translate,norm_mul,phase_norm,one_mul] using hPeak k
  have hTrace' := hTrace c hc v hv hPeak
  have hP := genuine_periodic_edges_of_discrete_trace_input μ rep A clk hOne hMul hA g d hg p hp hm
    b' hμ i₀ (hd i₀) (anchor_offset_zero_of_fixed_point Lmap b c i₀ hc) v hθ hPeak' hTrace'
  obtain ⟨B,L,C,q,hL,hC,hq,hq₁,hModel,hApprox⟩ := hP
  obtain ⟨C',hC',hNeg⟩ := early_discrete_edge_decay rep A v clk r hr.le hAR hK b'
  obtain ⟨C₀,hC₀,hNeg₀⟩ := early_discrete_edge_decay rep A v clk r hr.le hAR hK b
  let s := max r q
  have hs : 0<s := hq.trans_le (le_max_right _ _)
  have hs₁ : s<1 := max_lt hr₁ hq₁
  let T := ∑ i,d i
  have hT (i : I) : d i≤T := single_le_sum (fun j _=>Nat.zero_le (d j)) (mem_univ i)
  have hPos' : ∀ i j,0<power (kernel d R p) D i j := hPos D le_rfl
  obtain ⟨u,E,M,σ,hE,hM,hσ,hσ₁,hu,hHeight,hPhase⟩ := quantitative_localized_gauge_of_periodic_edges μ
    p Lmap b' hp hm hμ d R hd ω hω (peakHeight ν) hθ hPeak'
    B L hL hModel D hD hPos' T hT (add_nonneg hC hC') hs hs₁
    (fun n k i=>(hApprox n k i).trans
      (mul_le_mul (le_add_of_nonneg_right hC') (pow_le_pow_left₀ hq.le (le_max_right _ _) _) (by positivity)
        (add_nonneg hC hC')))
    (fun n k i hn=>(hNeg n k i hn).trans
      (mul_le_mul (le_add_of_nonneg_left hC) (pow_le_pow_left₀ hr.le (le_max_left _ _) _) (by positivity)
        (add_nonneg hC hC')))
  have hHeight' (n : ℕ) (k : K clk) :
      ‖fourier ν (ω n k)/shiftGauge ω u c n k-(peakHeight ν:ℂ)‖≤M*σ^(n/D) := by
    have e := normalized_fourier_translate (translate ν (-c)) ω u c n k
    rw [translate_undo] at e
    rw [e]
    exact hHeight n k
  obtain ⟨F,hF,hLoc⟩ := recover_localized_edge_gauge Lmap b c d R ω u hu hω T hT
    (add_nonneg hE.le hC₀) hs hs₁.le
    (fun n k i=>(hPhase n k i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀) (pow_nonneg hs.le _)))
    (fun n k i hn=>(hNeg₀ n k i hn).trans
      (mul_le_mul (le_add_of_nonneg_left hE.le) (pow_le_pow_left₀ hr.le (le_max_left _ _) _) (by positivity)
        (add_nonneg hE.le hC₀)))
  exact ⟨v,shiftGauge ω u c,F,s,M,σ,D,hv,hF,hs,hs₁,hM,hσ,hσ₁,hD,hPos',shift_gauge_unit ω u c hu,
    hω,hRadius,hDecay,hHeight',hLoc⟩

#print axioms quantitative_clock_of_discrete_traces
end PeakFlat.QuantitativeDiscreteTraceClock
