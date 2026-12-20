import SliceOscillations.Spectrum.LagWindows
import Mathlib.MeasureTheory.Integral.Average

/-! An integral form of the dyadic obstruction. The square-root
modulus divided by the square root of the angle fails the Dini condition. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Dini

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real Dyadic PerfectSupport

def interval (r : ℕ) := Icc (time r) (PowerEnvelope.scaleAt r)

def kernel (U : Set Torus) (t : ℝ) := Real.sqrt (Loss.drop U (t:Torus) / t) / t

def C := 3 * Real.sqrt (3*π/2)

theorem separated {i j : ℕ} (h : i < j) : Disjoint (interval i) (interval j) := by
  have b : PowerEnvelope.scaleAt j < time i := by
    have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [PowerEnvelope.scaleAt,time]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) a)
    rw [pow_succ,mul_comm ((2:ℝ)^i) 2]
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
  exact Set.disjoint_left.mpr fun _ u v => (not_le.mpr b) (u.1.trans v.2)

theorem disjoint : Pairwise (fun i j => Disjoint (interval i) (interval j)) := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact separated h
  exact (separated h).symm

theorem positive {r : ℕ} {t : ℝ} (m : t ∈ interval r) : 0 < t :=
  (Dyadic.positive r).trans_le m.1

theorem angular {r : ℕ} {t : ℝ} (m : t ∈ interval r) : (t:Torus) ∈ window r := by
  have a : ‖(t:Torus)‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr]
    · exact abs_of_pos (positive m)
    rw [abs_of_pos (positive m),abs_of_pos Real.two_pi_pos]
    linarith [m.2,(LagWindows.bounds r).2]
  change ‖(t:Torus)‖ ∈ interval r
  rwa [a]

theorem algebra (U : Set Torus) {r : ℕ} {t : ℝ} (m : t ∈ interval r) :
    Real.sqrt (2 * 2^r * Loss.drop U (t:Torus)) ≤
      C * ((PowerEnvelope.scaleAt r - time r) * kernel U t) := by
  have p := positive m
  have w : 2 * 2^r * t ≤ 3 * π / 2 := by
    have e := (le_div_iff₀ (by positivity : (0:ℝ) < 2^r)).mp m.2
    linarith
  have l : t ≤ 3 * (PowerEnvelope.scaleAt r - time r) := by
    apply m.2.trans
    rw [PowerEnvelope.scaleAt,time]
    exact le_of_eq (by ring)
  have k : 0 ≤ kernel U t := div_nonneg (Real.sqrt_nonneg _) p.le
  have eq : Real.sqrt (2 * 2^r * Loss.drop U (t:Torus)) =
      Real.sqrt (2 * 2^r * t) * (t * kernel U t) := by
    rw [kernel,mul_div_cancel₀ _ p.ne',← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [eq]
  apply le_trans (mul_le_mul (Real.sqrt_le_sqrt w) (mul_le_mul_of_nonneg_right l k)
    (mul_nonneg p.le k) (Real.sqrt_nonneg _))
  rw [C]
  exact le_of_eq (by ring)

theorem estimate (U : Set Torus) (r : ℕ) {f : ℝ → ℝ} (s : Integrable f volume)
    (eq : ∀ t ∈ interval r, f t = kernel U t) :
    ∃ x ∈ window r, Real.sqrt (2 * 2^r * Loss.drop U x) ≤
      C * ∫ y in interval r, f y := by
  have l := (LagWindows.bounds r).1
  have n : volume (interval r) ≠ 0 := by
    rw [interval,Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr l)).ne'
  have b : volume (interval r) ≠ ∞ := by rw [interval,Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  obtain ⟨t,m,h⟩ := exists_le_setAverage n b s.integrableOn
  rw [eq t m,setAverage_eq,smul_eq_mul,inv_mul_eq_div] at h
  have v : volume.real (interval r) = PowerEnvelope.scaleAt r - time r :=
    Real.volume_real_Icc_of_le l.le
  rw [v] at h
  exact ⟨_,angular m,(algebra U m).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (sub_pos.mpr l)).mp h) (by unfold C; positivity))⟩

theorem divergence {U : Set Torus} (h : ¬ Summable (amplitudes U)) {a : ℝ} (p : 0 < a) :
    ¬ IntegrableOn (kernel U) (Ioc 0 a) volume := by
  intro int
  let f := (Ioc 0 a).indicator (kernel U)
  have s : Integrable f volume := int.integrable_indicator measurableSet_Ioc
  have q : Summable (fun r => ∫ t in interval r, f t) :=
    (hasSum_integral_iUnion (s := interval) (fun _ => measurableSet_Icc)
      disjoint s.integrableOn).summable
  obtain ⟨r,u,b⟩ := ((Annuli.frequent h (q.mul_left C)).and_eventually
    (Annuli.shrink.eventually (gt_mem_nhds p))).exists
  have eq (t : ℝ) (m : t ∈ interval r) : f t = kernel U t :=
    indicator_of_mem (show t ∈ Ioc 0 a from ⟨positive m,m.2.trans (le_of_lt b)⟩) _
  obtain ⟨x,v,c⟩ := estimate U r s eq
  exact (not_le_of_gt (u x v)) (Real.sqrt_le_iff.mp c).2

end SliceOscillations.Spectrum.Dini
