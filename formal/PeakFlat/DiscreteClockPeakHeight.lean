import PeakFlat.CenterClockExtremizers

/-! Once the actual IFS has been reduced to a represented discrete
similarity group, the extremizing Fourier orbit, its genuine radii
and its common height follow without a postulated stopped mixture. -/
noncomputable section
namespace PeakFlat.DiscreteClockPeakHeight
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.DiscreteClockWords
  PeakFlat.ClockFrequencyOrbit PeakFlat.ClockCommonPeakHeight PeakFlat.CenterClockExtremizers
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
open scoped ENNReal NNReal RealInnerProductSpace
variable {G I V : Type*} [Group G] [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem actual_discrete_clock_peak_height (ν : Measure V) [IsProbabilityMeasure ν]
    (rep : G→* (V→L[ℝ] V)) (A : G) {r : ℝ} (hr : 0<r) (hr₁ : r<1)
    (hAR : ∀ x,‖(rep A).adjoint x‖=r*‖x‖) (clk : G→ℤ) (hOne : clk 1=0)
    (hMul : ∀ x y,clk (x*y)=clk x+clk y) (hA : clk A=1) [Fintype (K clk)]
    (hK : ∀ k : K clk,∀ x,‖(rep k.val).adjoint x‖=‖x‖)
    (g : I→G) (d : I→ℕ) (hg : ∀ i,clk (g i)=d i) (hd : ∀ i,0<d i)
    (hGen : ∀ a,∃ w,wordGroup g w=a)
    (p : I→ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1) (b : I→V)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>rep (g i) x+b i)) :
    ∃ v : V,r≤‖v‖ ∧
      (∀ k : K clk,Tendsto (fun n : ℕ=>‖fourier ν (omega rep A v clk n k)‖)
        atTop (𝓝 (peakHeight ν))) ∧
      (∀ (n : ℕ) (k : K clk),‖omega rep A v clk n k‖=‖v‖*r⁻¹^n) ∧
      (∀ k : K clk,Tendsto (omega rep A v clk · k) atBot (𝓝 0)) := by
  obtain ⟨v,η,N,hv,hη,hN,hPeak⟩ := center_extremizing_sequence ν rep A hr hr₁ hAR clk hOne
  let R := fun i=>PeakFlat.DiscreteClockWords.label clk hOne hMul A hA (g i) (d i) (hg i)
  obtain ⟨D,_hD,hPos⟩ := discrete_clock_transit_positive clk hOne hMul A hA d g hg hGen hd p hp
  have hRad := discrete_clock_radius rep A v clk r hr hAR hK
  refine ⟨v,hv,?_,hRad,discrete_clock_decay rep A v clk r hr hr₁ hAR hK⟩
  have hPos' : ∀ i j,0<power (kernel d R p) D i j := hPos D le_rfl
  have hNorm (s : State (K clk) d) :
      Tendsto (fun n : ℕ=>‖omega rep A v clk ((n:ℤ)-(lag d s:ℤ)) (slot d R s)‖)
        atTop atTop := by
    let m := lag d s
    have hInv : 1<r⁻¹ := (one_lt_inv₀ hr).mpr hr₁
    have hmTop : Tendsto (fun n : ℕ=>n-m) atTop atTop := by
      apply tendsto_atTop.mpr
      intro y
      exact (eventually_ge_atTop (y+m)).mono (fun n hy=>by omega)
    have H := (((tendsto_pow_atTop_atTop_of_one_lt hInv).const_mul_atTop
      (hr.trans_le hv)).comp hmTop)
    apply H.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    change ‖v‖*r⁻¹^(n-m)=‖omega rep A v clk ((n:ℤ)-(m:ℤ)) (slot d R s)‖
    rw [←Nat.cast_sub hn,hRad]
  have hFamily (j : ℕ) (n : ℤ) (k : K clk) (i : I) :
      (rep (g i)).adjoint (omega rep A (η j) clk n k)=
        omega rep A (η j) clk (n-d i) (R i k) :=
    clock_adjoint_shift rep A (η j) clk hOne hMul hA g d hg n k i
  have hLim (n : ℤ) (k : K clk) :
      Tendsto (fun j=>omega rep A (η j) clk n k) atTop (𝓝 (omega rep A v clk n k)) :=
    ((rep (A^(-n)*k.val)).adjoint.continuous.tendsto v).comp hη
  exact common_height_from_stopped_extremizers p (fun i=>rep (g i)) b ν (fun i=>(hp i).le)
    hm hν d R hd D hPos' (fun j=>omega rep A (η j) clk) hFamily N hN ⟨1,hOne⟩
    (omega rep A v clk) hLim hPeak hNorm

#print axioms actual_discrete_clock_peak_height
end PeakFlat.DiscreteClockPeakHeight
