import SliceOscillations.Averages.Shells

/-! An integrable potential for the prefix where two addresses split.
Each summand only tests agreement up to a fixed depth. -/

noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Majorant

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Shells

abbrev p := productLaw 169

def together (k : ℕ) (y : Stream) := symbolic (addr k y)

def charge (n : ℕ) (y : Stream) (k : ℕ) : Stream → ℝ :=
  (together k y).indicator (fun _ => cap n k)

def potential (n : ℕ) (y x : Stream) := ∑' k, charge n y k x

theorem positive (n : ℕ) (y : Stream) (k : ℕ) (x : Stream) :
    0 ≤ charge n y k x := by
  unfold charge
  exact Set.indicator_nonneg (fun _ _ => cap_nonneg n k) _

theorem integral_charge (n : ℕ) (y : Stream) (k : ℕ) :
    ∫ x, charge n y k x ∂p = term n k := by
  unfold charge together
  rw [integral_indicator (symbolic_meas _),setIntegral_const,measureReal_def,
    GaussianPins.mass,ENNReal.toReal_pow,ENNReal.toReal_inv,smul_eq_mul]
  norm_num [term,mul_comm]

theorem integrable_charge (n : ℕ) (y : Stream) (k : ℕ) :
    Integrable (charge n y k) p :=
  (integrable_const _).indicator (symbolic_meas _)

theorem integral_potential (n : ℕ) (y : Stream) :
    ∫ x, potential n y x ∂p = ∑' k, term n k := by
  have eq (k : ℕ) : (∫ x, ‖charge n y k x‖ ∂p) = term n k := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (positive n y k _),integral_charge]
  have sm : Summable fun k => ∫ x, ‖charge n y k x‖ ∂p := by
    simp_rw [eq]
    exact (total n).1
  unfold potential
  rw [← integral_tsum_of_summable_integral_norm (integrable_charge n y) sm]
  exact tsum_congr (integral_charge n y)

theorem integrable_potential (n : ℕ) (y : Stream) : Integrable (potential n y) p := by
  have pos : 0 < term n 0 := by
    unfold term cap
    split <;> positivity
  have a := (total n).1.tsum_pos (nonneg n) 0 pos
  by_contra notint
  rw [← integral_potential n y,integral_undef notint] at a
  exact lt_irrefl _ a

theorem dominates (n : ℕ) {k : ℕ} {y x : Stream} (h : x ∈ together k y) (d : x k ≠ y k) :
    cap n k ≤ potential n y x := by
  have sm : Summable (fun j => charge n y j x) := by
    refine summable_of_ne_finset_zero (s := Finset.range (k+1)) fun j hj => ?_
    have kj : k < j := by
      rw [Finset.mem_range] at hj
      omega
    have no : x ∉ together j y := fun a => d (a ⟨k,kj⟩)
    exact Set.indicator_of_notMem no _
  have le := sm.le_tsum k (fun j _ => positive n y j x)
  change charge n y k x ≤ potential n y x at le
  unfold charge at le
  rwa [Set.indicator_of_mem h] at le

end SliceOscillations.Averages.Majorant
