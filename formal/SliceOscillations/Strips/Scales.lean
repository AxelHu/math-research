import SliceOscillations.Strips.Rate

/-! Comparison between arbitrary radii and the discrete cylinder scales. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Scales

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem add (n k : ℕ) : r (n+k) * 125^k = r n := by
  rw [r,r,radius,radius,GPWords.scale_add]
  have p := scale_pos n
  change 25 * (scale n * (125:ℝ)^k)⁻¹ * _ = _
  field_simp

theorem step (n : ℕ) : r (n+1) * 125 = r n := by simpa using add n 1

theorem cutoff (n : ℕ) {R : ℝ} (h : 0 < R) :
    ∃ k : ℕ, r (n+k) ≤ R ∧ ∀ j < k, R < r (n+j) := by
  have t : Tendsto (fun k => r (n+k)) atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp shrinks).1.comp
      (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_left i n) tendsto_id)
  have m : ∃ k : ℕ, r (n+k) ≤ R :=
    (t.eventually (ge_mem_nhds h)).exists
  exact ⟨Nat.find m,Nat.find_spec m,fun _ u => lt_of_not_ge (Nat.find_min m u)⟩

theorem start {R : ℝ} (h : 0 < R) :
    ∃ n : ℕ, r n ≤ 125 * R ∧ (n = 0 ∨ R ≤ r n) := by
  obtain ⟨k,a,b⟩ := cutoff 0 h
  simp only [zero_add] at a b
  cases k with
  | zero => exact ⟨0,by linarith,Or.inl rfl⟩
  | succ k => exact ⟨k,by linarith [step k],Or.inr (b k (Nat.lt_succ_self _)).le⟩

theorem gain {n k : ℕ} {δ R : ℝ} (p : 0 < δ) (h : r n ≤ 125 * R) (l : δ < r (n+k)) :
    Rate.base^k ≤ Rate.base * (R/δ)^Rate.power := by
  have c := mul_le_mul_of_nonneg_right l.le (by positivity : (0:ℝ) ≤ 125^k)
  rw [add] at c
  have t : (125:ℝ)^k ≤ 125*(R/δ) := by
    rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
    exact c.trans h
  have a : 0 < R := by
    have u : 0 < r n := mul_pos (by norm_num) (rad_pos _)
    linarith
  have e := Real.rpow_le_rpow (by positivity) t Rate.power_pos.le
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 125),mul_comm (k:ℝ) Rate.power,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 125),Real.mul_rpow (by norm_num)
      (div_nonneg a.le p.le),Rate.identity] at e
  exact e

theorem discrete {n : ℕ} {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) (h : r n ≤ 125 * R) :
    ∃ k : ℕ, r (n+k) ≤ δ ∧ 13 / Rate.base * Rate.base^k ≤
      (13 * Rate.base) * (R/δ)^Rate.power := by
  obtain ⟨k,a,b⟩ := cutoff n p
  refine ⟨k,a,?_⟩
  have t := Rate.pos
  cases k with
  | zero =>
    have u := Real.one_le_rpow (show 1 ≤ R/δ from (one_le_div p).mpr d) Rate.power_pos.le
    have z : 1 ≤ Rate.base := Rate.identity ▸
      Real.one_le_rpow (by norm_num : 1 ≤ (125:ℝ)) Rate.power_pos.le
    rw [pow_zero,mul_one,div_le_iff₀ t]
    exact le_trans (by norm_num : (13:ℝ) ≤ 13*1*1*1)
      (by gcongr)
  | succ k =>
    have u := gain p h (b k (Nat.lt_succ_self _))
    rw [pow_succ,show 13 / Rate.base * (Rate.base^k * Rate.base) =
      13 * Rate.base^k by field_simp,mul_assoc]
    exact mul_le_mul_of_nonneg_left u (by norm_num)

end SliceOscillations.Strips.Scales
