import SliceOscillations.Spectrum.Centered
import Mathlib.Topology.Perfect

/-! The pure point measure assigns the squared centered Fourier
coefficients to distinct rotation frequencies. It has total mass
equal to the observed variance. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Atoms

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Centered

def freq (j : ℤ) := j • Rotation.shift

def atom (j : ℤ) : Measure Torus :=
  ENNReal.ofReal (Centered.mass j) • Measure.dirac (freq j)

def spectrum : Measure Torus := Measure.sum atom

theorem injective : Injective freq := by
  intro j k h
  have e : (j-k) • Rotation.shift = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact h
  have d : (addOrderOf Rotation.shift : ℤ) ∣ j-k := addOrderOf_dvd_iff_zsmul_eq_zero.mpr e
  rw [AddCircle.ergodic_add_right.mp Rotation.ergodic,Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at d
  exact d

theorem total : spectrum univ = ENNReal.ofReal (Distribution.Correlation.cov 0) := by
  rw [spectrum,Measure.sum_apply_of_countable]
  simp only [atom,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := Centered.mass) (fun j => sq_nonneg ‖mode j‖) Centered.total.summable]
  exact congrArg ENNReal.ofReal Centered.total.tsum_eq

instance finite : IsFiniteMeasure spectrum :=
  ⟨total.trans_lt ENNReal.ofReal_lt_top⟩

theorem inside {j : ℤ} {U : Set Torus} (h : freq j ∈ U) :
    atom j U = ENNReal.ofReal (Centered.mass j) := by
  rw [atom,Measure.smul_apply,Measure.dirac_apply_of_mem h,smul_eq_mul,mul_one]

theorem outside {j : ℤ} {U : Set Torus} (h : freq j ∉ U) :
    atom j U = 0 := by
  rw [atom,Measure.smul_apply,Measure.dirac_apply,indicator_of_notMem h,smul_zero]

theorem singleton (j : ℤ) : spectrum {freq j} = ENNReal.ofReal (Centered.mass j) := by
  rw [spectrum,Measure.sum_apply_of_countable]
  rw [tsum_eq_single j]
  · exact inside rfl
  exact fun _ u => outside (fun h => u (injective h))

theorem no_dc : spectrum {0} = 0 := by
  have s := singleton 0
  simpa only [freq,zero_smul,Centered.mass,Centered.zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
    ENNReal.ofReal_zero] using s

theorem positive {U : Set Torus} :
    0 < spectrum U ↔ ∃ j : ℤ, freq j ∈ U ∧ mode j ≠ 0 := by
  constructor
  · intro h
    by_contra! ne
    apply h.ne'
    rw [spectrum,Measure.sum_apply_eq_zero]
    intro j
    by_cases u : freq j ∈ U
    · rw [inside u,Centered.mass,ne j u,norm_zero]
      norm_num
    exact outside u
  rintro ⟨j,u,p⟩
  have b : 0 < Centered.mass j := sq_pos_of_pos (norm_pos_iff.mpr p)
  have a : 0 < spectrum {freq j} := (singleton j).symm ▸ ENNReal.ofReal_pos.mpr b
  exact a.trans_le (measure_mono (singleton_subset_iff.mpr u))

theorem supported {j : ℤ} (p : mode j ≠ 0) : freq j ∈ spectrum.support :=
  (Measure.mem_support_iff_forall _).mpr fun _ h =>
    positive.mpr ⟨j,mem_of_mem_nhds h,p⟩

end SliceOscillations.Spectrum.Atoms
