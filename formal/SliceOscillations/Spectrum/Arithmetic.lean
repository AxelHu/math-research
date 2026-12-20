import SliceOscillations.Spectrum.Localization

/-! Every arithmetic sublattice carries divergent total amplitude.
The same argument works on each residue class containing a nonzero
Fourier coefficient. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Arithmetic

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Distribution

theorem mean (f : Torus → ℝ) :
    (∫ x, f x ∂Residual.haar) = Distribution.ErgodicMean.mean volume f := by
  have m : (volume : Measure Torus).real univ = 2*Real.pi := by
    rw [measureReal_def,AddCircle.measure_univ,ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [Distribution.ErgodicMean.mean,m,Residual.haar,AddCircle.integral_haarAddCircle,
    smul_eq_mul,inv_mul_eq_div]

theorem constant_mode : fourierCoeff Residual.width 0 = (Angles.value id : ℂ) := by
  unfold fourierCoeff
  simp only [neg_zero,fourier_zero,one_smul,Residual.width]
  rw [integral_complex_ofReal,mean]
  rfl

theorem nonzero : fourierCoeff Residual.width 0 ≠ 0 := by
  rw [constant_mode]
  exact Complex.ofReal_ne_zero.mpr Distribution.Statistics.pos.ne'

theorem progression {q : ℕ} (p : 0 < q) {j : ℤ} (h : fourierCoeff Residual.width j ≠ 0) :
    ¬ Summable (Cut.amplitude Residual.width {n : ℤ | (q : ℤ) ∣ n-j}) := by
  let z : Torus := ((2*Real.pi/q:ℝ) : Torus)
  have ord : addOrderOf z = q := AddCircle.addOrderOf_period_div p
  have tor (n : ℤ) : q • (n • z) = 0 := by
    have eq : q • z = 0 := ord ▸ addOrderOf_nsmul_eq_zero z
    rw [smul_comm,eq,smul_zero]
  let F := {x : Torus | q • x = 0} \ {j • z}
  have closed : IsClosed F := (AddCircle.finite_torsion (2*Real.pi) p).diff.isClosed
  have mem : Fᶜ ∈ 𝓝 (j • z) :=
    closed.isOpen_compl.mem_nhds (fun a => a.2 rfl)
  have eq : {n : ℤ | n • z ∈ Fᶜ} = {n : ℤ | (q : ℤ) ∣ n-j} := by
    ext n
    change ¬ (q • (n • z) = 0 ∧ n • z ∉ ({j • z} : Set Torus)) ↔ (q:ℤ) ∣ n-j
    have e : ((addOrderOf z : ℤ) ∣ n-j) ↔ (n-j) • z = 0 :=
      addOrderOf_dvd_iff_zsmul_eq_zero
    rw [ord,sub_smul,sub_eq_zero] at e
    simp only [tor,eq_self,true_and,mem_singleton_iff,not_not]
    exact e.symm
  rw [← eq]
  exact Localization.one signal h z mem

theorem multiples {q : ℕ} (p : 0 < q) :
    ¬ Summable (Cut.amplitude Residual.width {n : ℤ | (q : ℤ) ∣ n}) := by
  simpa only [sub_zero] using progression p nonzero

end SliceOscillations.Spectrum.Arithmetic
