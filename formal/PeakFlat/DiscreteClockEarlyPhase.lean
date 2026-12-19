import PeakFlat.ClockFrequencyOrbit
import PeakFlat.Packing
import PeakFlat.LowPassSchwartz

/-! Negative-clock edge localization follows directly from the
geometric size of the actual frequencies. -/
noncomputable section
namespace PeakFlat.DiscreteClockEarlyPhase
open Finset PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords
  PeakFlat.LowPassSchwartz PeakFlat.Packing
open scoped RealInnerProductSpace
variable {G V I : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem early_clock_norm (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (r : ℝ) (hA : ∀ x,‖(rep A).adjoint x‖=r*‖x‖)
    (hK : ∀ (k : K clk) x,‖(rep k.val).adjoint x‖=‖x‖) (k : K clk)
    (n : ℤ) (hn : n≤0) : ‖omega rep A v clk n k‖=‖v‖*r^n.natAbs := by
  have h : -n=(n.natAbs:ℤ) := by rw [Int.natCast_natAbs,abs_of_nonpos hn]
  rw [omega,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,hK,h,zpow_natCast,nat_shift_norm rep A r hA,mul_comm]

omit [CompleteSpace V] in
theorem phase_minus_one_upper (x y : V) :
    ‖phase x y-1‖≤(4*Real.pi)*‖x‖*‖y‖ := by
  have h := phase_lipschitz.dist_le_mul (2*Real.pi*inner ℝ y x) 0
  rw [dist_zero_right,Real.norm_eq_abs,dist_eq_norm] at h
  simp only [NNReal.coe_ofNat,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at h
  change ‖phase x y-1‖≤_ at h
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)] at h
  have H := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y x)
    (show 0≤2*(2*Real.pi) by positivity)
  nlinarith only [h,H]

theorem early_discrete_edge_decay [Fintype I]
    (rep : G→* (V→L[ℝ] V)) (A : G) (v : V) (clk : G→ℤ)
    (r : ℝ) (hr : 0≤r) (hA : ∀ x,‖(rep A).adjoint x‖=r*‖x‖)
    (hK : ∀ (k : K clk) x,‖(rep k.val).adjoint x‖=‖x‖) (b : I→V) :
    ∃ C≥0,∀ n (k : K clk) i,n≤0 → ‖phase (omega rep A v clk n k) (b i)-1‖≤C*r^n.natAbs := by
  let C := (4*Real.pi)*‖v‖*(∑ i,‖b i‖)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n k i hn
  have h := phase_minus_one_upper (omega rep A v clk n k) (b i)
  rw [early_clock_norm rep A v clk r hA hK k n hn] at h
  refine h.trans ?_
  have hM : ‖b i‖≤∑ j,‖b j‖ :=
    single_le_sum (fun j _=>norm_nonneg (b j)) (mem_univ i)
  have := mul_le_mul_of_nonneg_left hM (show 0≤(4*Real.pi)*(‖v‖*r^n.natAbs) by positivity)
  dsimp [C]
  nlinarith only [this]

#print axioms early_discrete_edge_decay
end PeakFlat.DiscreteClockEarlyPhase
