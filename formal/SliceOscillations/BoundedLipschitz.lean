import SliceOscillations.PanelIntegrals
import SliceOscillations.PanelExcess

/-! The bounded Lipschitz error at a finite level. Every bound holds
for every possible choice of one point in each hit word. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.BoundedLipschitz

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells PanelSums PanelExcess Main

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞} {n k : ℕ}

def comparisons (v : Circle) (y : ℝ) (M : ℝ≥0∞) {n : ℕ} (x : Word n → ℂ) :=
  {t : ℝ | ∃ φ : ℂ → ℝ, Test (slice v y) φ ∧
    t = |evaluate v y x φ - M.toReal * ∫ z, φ z ∂κ v y|}

def dBL (v : Circle) (y : ℝ) (M : ℝ≥0∞) {n : ℕ} (x : Word n → ℂ) :=
  sSup (comparisons v y M x)

def loss (v : Circle) (y : ℝ) (M : ℝ≥0∞) (n : ℕ) :=
  |realCount v y univ n - M.toReal|

theorem const_test (v : Circle) (y : ℝ) (M : ℝ≥0∞) (x : Word n → ℂ) :
    loss v y M n ∈ comparisons v y M x := by
  refine ⟨fun _ => 1,⟨measurable_const,fun _ _ => by norm_num,?_⟩,?_⟩
  · intro z _ t _
    rw [sub_self,abs_zero]
    exact dist_nonneg
  simp only [loss,eval_one,integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul,mul_one]

theorem triangle {u p q t a b c : ℝ}
    (left : |u - p| ≤ a) (middle : |p - q| ≤ b) (right : |t - q| ≤ c) :
    |u - t| ≤ b + (a + c) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp left
  obtain ⟨h₃,h₄⟩ := abs_le.mp middle
  obtain ⟨h₅,h₆⟩ := abs_le.mp right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem source_error (law : AtValue v y M) {φ : ℂ → ℝ} (fint : Integrable φ (κ v y))
    (b : Word k → ℝ) {δ : ℝ} (close : ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ δ) :
    |M.toReal * (∫ z, φ z ∂κ v y) - ∑ w, expected v y M w * b w| ≤ M.toReal * δ := by
  have eq : (∑ w, expected v y M w * b w) =
      M.toReal * ∑ w, (κ v y (cell w)).toReal * b w := by
    simp only [expected,Finset.mul_sum,mul_assoc]
  rw [eq,← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (PanelIntegrals.error law.supported fint b close)
    ENNReal.toReal_nonneg

theorem finite_test (law : AtValue v y M) (kn : k ≤ n)
    {x : Word n → ℂ} (hx : Representatives v y x) {t : ℝ} (ht : t ∈ comparisons v y M x) :
    t ≤ M.toReal - realCount v y univ n + 2 * excess v y M k n +
      (realCount v y univ n + M.toReal) * r k := by
  obtain ⟨φ,hφ,rfl⟩ := ht
  obtain ⟨b,bound,close⟩ := approximate hφ k
  have a := PanelSums.error hx kn b close
  have h := source_error law (PanelIntegrals.integrable_test law.supported hφ) b close
  have mid := finite_estimate (fun w : Word k => realCount v y (cell w) n)
    (expected v y M) b bound
  have total : ∑ w : Word k, expected v y M w = M.toReal := by
    unfold expected
    rw [← Finset.mul_sum,PanelIntegrals.all_cells law.supported,mul_one]
  rw [total,all_counts v y kn] at mid
  rw [add_mul]
  exact triangle a mid h

theorem at_depth (law : AtValue v y M) (kn : k ≤ n)
    {x : Word n → ℂ} (hx : Representatives v y x) :
    0 ≤ dBL v y M x - loss v y M n ∧
      dBL v y M x - loss v y M n ≤ 2 * excess v y M k n +
        (realCount v y univ n + M.toReal) * r k := by
  have cap (t : ℝ) (ht : t ∈ comparisons v y M x) := finite_test law kn hx ht
  have h := const_test v y M x
  have upper : dBL v y M x ≤ M.toReal - realCount v y univ n +
      2 * excess v y M k n + (realCount v y univ n + M.toReal) * r k :=
    csSup_le ⟨_,h⟩ (fun t ht => cap t ht)
  have lower : loss v y M n ≤ dBL v y M x :=
    le_csSup ⟨_,fun t ht => cap t ht⟩ h
  refine ⟨sub_nonneg.mpr lower,?_⟩
  have l : M.toReal - realCount v y univ n ≤ loss v y M n := by
    rw [loss,abs_sub_comm]
    exact le_abs_self _
  linarith

end SliceOscillations.BoundedLipschitz
