import SliceOscillations.RepresentativeCells

/-! An explicit majorant for the first differing digit in the
125/169 grid. Cancellation is only used before the marked level. -/

noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Shells

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

def ratio : ℝ := 125/169

def cap (n k : ℕ) : ℝ :=
  if k < n then 100 * ((125:ℝ)^k)^2 / 125^n else 2 * 125^k

def term (n k : ℕ) : ℝ := cap n k * (169:ℝ)⁻¹^k

theorem cap_nonneg (n k : ℕ) : 0 ≤ cap n k := by
  unfold cap
  split <;> positivity

theorem nonneg (n k : ℕ) : 0 ≤ term n k :=
  mul_nonneg (cap_nonneg n k) (by positivity)

theorem zero (k : ℕ) : term 0 k = 2 * ratio^k := by
  rw [term,cap,if_neg (Nat.not_lt_zero _),mul_assoc,← mul_pow,ratio,div_eq_mul_inv]

theorem step (n k : ℕ) : term (n+1) (k+1) = ratio * term n k := by
  simp only [term,cap,ratio,Nat.succ_lt_succ_iff,pow_succ]
  split <;> ring

theorem first (n : ℕ) : term (n+1) 0 = 100 * (125:ℝ)⁻¹^(n+1) := by
  rw [term,cap,if_pos (Nat.zero_lt_succ n),pow_zero,pow_zero,one_pow,mul_one,mul_one,
    inv_pow,div_eq_mul_inv]

theorem total (n : ℕ) :
    Summable (term n) ∧ (∑' k, term n k) + 11/10 * (125:ℝ)⁻¹^n ≤ 9 * ratio^n := by
  induction n with
  | zero =>
    have eq : term 0 = fun k => 2 * ratio^k := funext zero
    have p : 0 ≤ ratio := by norm_num [ratio]
    have l : ratio < 1 := by norm_num [ratio]
    rw [eq]
    refine ⟨(summable_geometric_of_lt_one p l).mul_left _,?_⟩
    rw [tsum_mul_left,tsum_geometric_of_lt_one p l]
    norm_num [ratio]
  | succ n ih =>
    have h : (fun k => term (n+1) (k+1)) = fun k => ratio * term n k :=
      funext (step n)
    have sm : Summable (term (n+1)) := by
      rw [← summable_nat_add_iff 1,h]
      exact ih.1.mul_left _
    refine ⟨sm,?_⟩
    rw [sm.tsum_eq_zero_add,first,h,tsum_mul_left,pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_left ih.2 (by norm_num [ratio] : 0 ≤ ratio)
    have b : 0 ≤ (125:ℝ)⁻¹^n := by positivity
    unfold ratio at a ⊢
    linarith

theorem bound (n : ℕ) : (∑' k, term n k) ≤ 9 * ratio^n :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ 11/10 * (125:ℝ)⁻¹^n)).trans (total n).2

theorem summable_ratios : Summable (fun n => ratio^n) :=
  summable_geometric_of_lt_one (by norm_num [ratio]) (by norm_num [ratio])

end SliceOscillations.Averages.Shells
