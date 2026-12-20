import SliceOscillations.Spectrum.Loss
import Mathlib.Data.Nat.Log

/-! The shell at level r contains at most 2·2ʳ nonzero signed
frequencies. Each of their cosine losses is at least one across an entire annulus. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Dyadic

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real
open PerfectSupport

def level (j : ℤ) := Nat.log 2 j.natAbs

def time (r : ℕ) : ℝ := π / (2 * 2^r)

def arc (r : ℕ) : Torus := time r

theorem positive (r : ℕ) : 0 < time r := by unfold time; positivity

theorem size (r : ℕ) : ‖arc r‖ = time r := by
  rw [arc,(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr]
  · exact abs_of_pos (positive r)
  rw [abs_of_pos (positive r),abs_of_pos Real.two_pi_pos,time]
  have h : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_pos]

theorem small : Tendsto arc atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [size,time,← div_div]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem magnitudes {r : ℕ} {j : ℤ} (h : level j = r) (z : j ≠ 0) :
    2 ^ r ≤ j.natAbs ∧ j.natAbs < 2 * 2^r := by
  rw [← h,level,mul_comm 2,← pow_succ]
  exact ⟨Nat.pow_log_le_self _ (Int.natAbs_pos.mpr z).ne',
    Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem capacity {s : Finset ℤ} {r : ℕ}
    (h : ∀ j ∈ s, level j = r) (z : 0 ∉ s) : s.card ≤ 2 * 2^r := by
  let m := ((2^r:ℕ):ℤ)
  let A := Finset.Ico m (2*m)
  let B := Finset.Ioc (-2*m) (-m)
  have b : s ⊆ A ∪ B := by
    intro j p
    obtain ⟨u,v⟩ := magnitudes (h j p) (fun e => z (e ▸ p))
    simp only [A,B,Finset.mem_union,Finset.mem_Ico,Finset.mem_Ioc,m]
    omega
  apply le_trans (Finset.card_le_card b)
  apply le_trans (Finset.card_union_le _ _)
  rw [show A = Finset.Ico m (2*m) from rfl,show B = Finset.Ioc (-2*m) (-m) from rfl,
    Int.card_Ico,Int.card_Ioc]
  unfold m
  omega

def window (r : ℕ) := {x : Torus | time r ≤ ‖x‖ ∧ ‖x‖ ≤ (3*π/4) / 2^r}

theorem in_window (r : ℕ) : arc r ∈ window r := by
  simp only [window,mem_setOf_eq,size,time,le_refl,true_and,← div_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)

theorem price {j : ℤ} {r : ℕ} (h : level j = r) (z : j ≠ 0)
    {x : Torus} (w : x ∈ window r) :
    1 ≤ 1 - Real.cos (|(j:ℝ)| * ‖x‖) := by
  obtain ⟨u,v⟩ := magnitudes h z
  have u' : (((2^r:ℕ)):ℤ) ≤ |j| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast u
  have v' : |j| ≤ ((2 * 2^r:ℕ):ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast v.le
  have a : (2:ℝ)^r ≤ |(j:ℝ)| := by exact_mod_cast u'
  have b : |(j:ℝ)| ≤ 2 * (2:ℝ)^r := by exact_mod_cast v'
  apply Radians.upper
  · apply le_trans _ (mul_le_mul a w.1 (positive r).le (abs_nonneg _))
    rw [time,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  apply le_trans (mul_le_mul b w.2 (norm_nonneg _) (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

end SliceOscillations.Spectrum.Dyadic
