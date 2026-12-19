import PeakFlat.TrueLocalizedTestBounds
import PeakFlat.ActualQuantitativeClockRows
import PeakFlat.LinearClockWidth
import PeakFlat.LargestCellFromPhaseTest

/-! At a genuine localized positive Fourier clock, linearly spaced
blocks give the largest-cell deficit lower bound theta^m/m. All
probabilistic and frequency-count steps use the literal convolution. -/
noncomputable section
namespace PeakFlat.ClockLargestCellRate
open MeasureTheory Filter Topology Finset Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal PeakFlat.ActualLocalPhaseClock
  PeakFlat.PaddedPhaseGauge PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.LocalClockTailError PeakFlat.IndependentBlockMean PeakFlat.TruePhaseTestLimit
  PeakFlat.TrueLocalizedTestBounds PeakFlat.ActualQuantitativeClockRows PeakFlat.LinearClockWidth
  PeakFlat.LargestCellFromPhaseTest PeakFlat.ActualRieszCells PeakFlat.ConvolutionEntropy
  PeakFlat.MeshInfinityDimensions PeakFlat.PhaseTestTail
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem clock_largest_cell_deficit_lower
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (θ : ℝ) (hθ : 0<θ) (hθ₁ : θ≤1)
    {C q M τ growth scale : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hM : 0≤M) (hτ : 0≤τ) (hτ₁ : τ<1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (hHeight : ∀ n : ℕ,‖fourier ν (ω n k)/u n k-(θ:ℂ)‖≤M*τ^(n/D))
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j)
    (hGrow : 1<growth) (hScale : 0<scale)
    (hOrbit : ∀ n : ℕ,‖ω (n:ℤ) k‖=scale*growth^n)
    {Q : ℝ≥0} (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ)) :
    ∃ c>0,∀ᶠ m : ℕ in atTop,
      c*θ^m/(m:ℝ)≤(finrank ℝ V:ℝ)-upperInfinityDim (convolutionPower ν m) := by
  obtain ⟨M',hM',γ,hγ,hRow⟩ := actual_raw_block_geometric_row p A b ν hp hm hν d R hd ω hω hDecay
    u hu k (θ:ℂ) hM hτ hτ₁ hC hq hq₁ hLoc D hD hPos hHeight π hπ hπ₁ hπP
  obtain ⟨L,hL,H⟩ := linear_clock_width_both_errors D hD hC hM'.le hq.le hq₁ hγ.1.le hγ.2 hθ
  let T := Real.log growth
  have hT : 0<T := Real.log_pos hGrow
  let c := (8*((4*L+3:ℕ):ℝ)*T)⁻¹
  have hc : 0<c := inv_pos.mpr (by positivity)
  have hCG : Tendsto (fun m : ℕ=>center (L*m) 0) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm'
    have HH := Nat.mul_le_mul_right m (show 1≤L by omega)
    simp only [Nat.one_mul] at HH
    unfold center
    omega
  have hSG : Tendsto (fun m : ℕ=>stride (L*m)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with m hm'
    have HH := Nat.mul_le_mul_right m (show 1≤L by omega)
    simp only [Nat.one_mul] at HH
    unfold stride
    omega
  have hG := tendsto_pow_atTop_atTop_of_one_lt hGrow
  have hInit := (hG.comp hCG).eventually (eventually_ge_atTop (4/scale))
  have hJump := (hG.comp hSG).eventually (eventually_ge_atTop (4:ℝ))
  refine ⟨c,hc,?_⟩
  filter_upwards [H,hInit,hJump,eventually_ge_atTop (1:ℕ)] with m hm' h₀ h₄ hm₁
  let r := L*m
  let ξ (j : ℕ) := ω (center r j) k
  let w (j : ℕ) := ((padGauge u (center r j) k)^m)⁻¹
  let G := growth^stride r
  have hG₁ : 1<G := one_lt_pow₀ hGrow (by unfold stride; omega)
  have hFirst : 4≤‖ξ 0‖ := by
    have HH := (div_le_iff₀ hScale).mp (show 4/scale≤growth^center r 0 from h₀)
    change 4≤‖ω (center r 0:ℤ) k‖
    rw [hOrbit,mul_comm]
    exact HH
  have hEq (j : ℕ) : ‖ξ (j+1)‖=G*‖ξ j‖ := by
    simp only [ξ,hOrbit,G,center]
    rw [show (j+1)*stride r+2*r+1=(j*stride r+2*r+1)+stride r by rw [Nat.succ_mul]; omega,
      pow_add]
    ring
  have hL' (j : ℕ) : 4*‖ξ j‖≤‖ξ (j+1)‖ := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (show 4≤G from h₄) (norm_nonneg _)
  have hw (j : ℕ) : ‖w j‖=1 := by simp only [w,norm_inv,norm_pow,pad_norm u hu,one_pow,inv_one]
  have hMoment (n : ℕ) :
      (1+θ^m/4)^n≤∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (1/2) x ∂(convolutionPower ν m) := by
    exact (true_localized_phase_test_moments p A b ν hp hm hν d R hd ω hω hDecay u hu k m r n
      hC hq.le hq₁ hθ.le hθ₁ hLoc (hRow r) hm'.1 hm'.2).1
  letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
  have Hdim := infinity_dimension_from_lacunary_phase_tests (convolutionPower ν m)
    (R:=((m:ℕ):ℝ)*(Q:ℝ)) (by positivity)
    (PeakFlat.ActualMeshRate.ae_convolutionPower_norm ν Q hSupp m)
    ξ w hw hL' hFirst hG₁ (fun j=>(hEq j).le) (pow_pos hθ _) hMoment
  have hUpper : Real.log G≤((4*L+3:ℕ):ℝ)*(m:ℝ)*T := by
    have hB : stride r≤(4*L+3)*m := by
      unfold stride r
      rw [Nat.add_mul,←Nat.mul_assoc]
      have h := Nat.mul_le_mul_left 3 hm₁
      simpa only [Nat.mul_one] using Nat.add_le_add_left h (4*L*m)
    unfold G
    rw [Real.log_pow]
    have HH := mul_le_mul_of_nonneg_right (show (stride r:ℝ)≤((4*L+3:ℕ):ℝ)*(m:ℝ) from by
      exact_mod_cast hB) hT.le
    exact HH
  have hB : 0≤θ^m ∧ θ^m≤1 := ⟨pow_nonneg hθ.le _,pow_le_one₀ hθ.le hθ₁⟩
  have hLog : θ^m/8≤Real.log (1+θ^m/4) := by
    exact ((le_div_iff₀ (by positivity : 0<θ^m/4+2)).mpr (by
      nlinarith only [hB.1,mul_nonneg hB.1 (sub_nonneg.mpr hB.2)])).trans
      (Real.le_log_one_add_of_nonneg (show 0≤θ^m/4 by positivity))
  have hGain := div_le_div_of_nonneg_left (show 0≤θ^m/8 by positivity) (Real.log_pos hG₁) hUpper
  have hGain' := hGain.trans (div_le_div_of_nonneg_right hLog (Real.log_pos hG₁).le)
  have e : c*θ^m/(m:ℝ)=(θ^m/8)/(((4*L+3:ℕ):ℝ)*(m:ℝ)*T) := by
    unfold c
    ring
  rw [e]
  linarith only [hGain',Hdim]

#print axioms clock_largest_cell_deficit_lower
end PeakFlat.ClockLargestCellRate
