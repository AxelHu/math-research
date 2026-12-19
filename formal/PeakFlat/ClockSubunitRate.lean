import PeakFlat.TrueLocalizedTestBounds
import PeakFlat.ActualQuantitativeClockRows
import PeakFlat.LinearClockWidth
import PeakFlat.SubunitCellEntropyFromTests
import PeakFlat.MeshSubunitDimensions

/-! At a genuine localized positive Fourier clock, linearly spaced
blocks give the lower deficit of order theta^(2m)/m for every
positive Rényi order below one. -/
noncomputable section
namespace PeakFlat.ClockSubunitRate
open MeasureTheory Filter Topology Finset Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal PeakFlat.ActualLocalPhaseClock
  PeakFlat.PaddedPhaseGauge PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.LocalClockTailError PeakFlat.IndependentBlockMean PeakFlat.TruePhaseTestLimit
  PeakFlat.TrueLocalizedTestBounds PeakFlat.ActualQuantitativeClockRows PeakFlat.LinearClockWidth
  PeakFlat.SubunitCellEntropyFromTests PeakFlat.ActualRieszCells PeakFlat.ConvolutionEntropy
  PeakFlat.MeshSubunitDimensions PeakFlat.MeshRenyiDimensions PeakFlat.MeshRenyiCollision PeakFlat.PhaseTestTail
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem clock_subunit_deficit_lower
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
    {Q : ℝ≥0} (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ)) {order : ℝ} (ho : 0<order) (ho₁ : order<1) :
    ∃ c>0,∀ᶠ m : ℕ in atTop,
      c*θ^(2*m)/(m:ℝ)≤(finrank ℝ V:ℝ)-renyiUpperDim (convolutionPower ν m) ((m:ℝ)*(Q:ℝ)) order := by
  obtain ⟨M',hM',γ,hγ,hRow⟩ := actual_raw_block_geometric_row p A b ν hp hm hν d R hd ω hω hDecay
    u hu k (θ:ℂ) hM hτ hτ₁ hC hq hq₁ hLoc D hD hPos hHeight π hπ hπ₁ hπP
  obtain ⟨L,hL,H⟩ := linear_clock_width_both_errors D hD hC hM'.le hq.le hq₁ hγ.1.le hγ.2 hθ
  let T := Real.log growth
  have hT : 0<T := Real.log_pos hGrow
  have hO : 0<1-order := sub_pos.mpr ho₁
  let c := (min order (1-order))/(64*(1-order)*((4*L+3:ℕ):ℝ)*T)
  have hc : 0<c := div_pos (lt_min ho hO) (by positivity)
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
      (∫ x,phaseTest (phaseMode ξ (fun j : Fin n=>w j)) (-θ^m/8) x ∂(convolutionPower ν m))≤(1-(θ^m)^2/16)^n := by
    exact (true_localized_phase_test_moments p A b ν hp hm hν d R hd ω hω hDecay u hu k m r n
      hC hq.le hq₁ hθ.le hθ₁ hLoc (hRow r) hm'.1 hm'.2).2
  let μ := convolutionPower ν m
  let R' := ((m:ℕ):ℝ)*(Q:ℝ)
  letI : IsProbabilityMeasure μ := convolutionPower_probability ν m
  have hB := PeakFlat.ActualMeshRate.ae_convolutionPower_norm ν Q hSupp m
  have hP : 0≤θ^m ∧ θ^m≤1 := ⟨pow_nonneg hθ.le _,pow_le_one₀ hθ.le hθ₁⟩
  obtain ⟨C',hC'⟩ := actual_subunit_entropy_from_negative_tests μ
    (R:=R') (by unfold R'; positivity) hB ξ w hw hL' hFirst hG₁
    (fun j=>(hEq j).le) hP.1 hP.2 ho ho₁ hMoment
  obtain ⟨D',hD'⟩ := PeakFlat.MeshShannonCollision.shannon_entropy_from_pair_ball μ hB zero_lt_one (s:=0)
    (fun ρ _=>by simpa only [Real.rpow_zero,one_mul] using
      (MeasureTheory.measureReal_le_one (μ:=PeakFlat.FourierCollision.differenceLaw μ) (s:=Metric.closedBall (0:V) ρ)))
  have hLo : ∀ᶠ h : ℝ in 𝓝[>] 0,(0:ℝ)*Real.log h⁻¹-D'≤meshRenyi μ R' h order := by
    filter_upwards [hD',(show ∀ᶠ h : ℝ in 𝓝[>] 0,0<h from self_mem_nhdsWithin)] with h hD h₀
    exact hD.trans (PeakFlat.SubunitRenyiOrders.shannon_le_subunit_renyi _ _ ho₁
      (fun _ hz=>PeakFlat.EuclideanGrid.occupied_positive μ hz) (PeakFlat.MeshMaxMass.occupied_probability_sum μ h₀ hB))
  have Hdim := (renyi_dim_bounds_from_entropy μ (A:=C') (B:=D') hC' hLo).2.2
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
  have Hden := mul_le_mul_of_nonneg_left hUpper (show 0≤64*(1-order) by positivity)
  have hGain := div_le_div_of_nonneg_left
    (show 0≤min order (1-order)*(θ^m)^2 by positivity)
    (mul_pos (mul_pos (by norm_num : (0:ℝ)<64) hO) (Real.log_pos hG₁)) Hden
  have e : c*θ^(2*m)/(m:ℝ)=
      (min order (1-order))*(θ^m)^2/(64*(1-order)*(((4*L+3:ℕ):ℝ)*(m:ℝ)*T)) := by
    have he : θ^(2*m)=(θ^m)^2 := by rw [mul_comm,pow_mul]
    rw [he]
    unfold c
    rw [div_mul_eq_mul_div,div_div]
    congr 1
    ring
  rw [e]
  change _≤(finrank ℝ V:ℝ)-renyiUpperDim μ R' order
  linarith only [hGain,Hdim]

#print axioms clock_subunit_deficit_lower
end PeakFlat.ClockSubunitRate
