import SliceOscillations.Scalars.Atoms

/-! The forward branch average on scalar functions. Its normalization
is the probability of a word, independent of the starting direction. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Prefix

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def probability (k : ℕ) : ℝ := ((169:ℝ)^k)⁻¹

def avg (v : Circle) (k : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  probability k * ∑ w : Word k, f (branch v w z)

theorem positive (k : ℕ) : 0 < probability k := by unfold probability; positivity

theorem normalize (k : ℕ) (c : ℝ) : probability k * ∑ _ : Word k, c = c := by
  simp only [probability,Finset.sum_const,Finset.card_univ,GPWords.size,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (by positivity)]

theorem measurable (v : Circle) (k : ℕ) {f : ℝ → ℝ} (m : Measurable f) :
    Measurable (avg v k f) := measurable_const.mul (Finset.measurable_sum _ fun w _ =>
      m.comp (continuous_branch v w).measurable)

theorem oscillation (v : Circle) (k : ℕ) (f g : ℝ → ℝ) (z : ℝ) :
    |avg v k f z - avg v k g z| ≤ avg v k (fun t => |f t - g t|) z := by
  rw [avg,avg,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_pos (positive k)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (positive k).le

theorem mapped (v : Circle) {k : ℕ} (w : Word k) :
    volume.map (branch v w) = ENNReal.ofReal (scale k) • (volume : Measure ℝ) := by
  ext A m
  rw [Measure.map_apply (continuous_branch _ _).measurable m,GPProjectedCylinders.length,
    Measure.smul_apply,smul_eq_mul]

theorem integrable (v : Circle) {k : ℕ} (w : Word k) {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (fun z => f (branch v w z)) := by
  have a : Integrable f (volume.map (branch v w)) := by
    rw [mapped]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact a.comp_measurable (continuous_branch _ _).measurable

theorem maps (v : Circle) (k : ℕ) {f : ℝ → ℝ} (h : Integrable f) :
    Integrable (avg v k f) :=
  (integrable_finset_sum _ (fun w _ => integrable v w h)).const_mul _

theorem substitution (v : Circle) {k : ℕ} (w : Word k)
    {f : ℝ → ℝ} (h : Measurable f) {A : Set ℝ} (m : MeasurableSet A) :
    (∫ z in A, f (branch v w z)) = scale k * ∫ y in Branches.inverse v w ⁻¹' A, f y := by
  have identity : branch v w ⁻¹' (Branches.inverse v w ⁻¹' A) = A := by
    ext y
    simp only [mem_preimage,Branches.left]
  have a := setIntegral_map (μ := (volume : Measure ℝ)) (g := branch v w)
    ((continuous_inverse v w).measurable m) h.aestronglyMeasurable
    (continuous_branch v w).measurable.aemeasurable
  rw [mapped,identity,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (scale_pos k).le,smul_eq_mul] at a
  exact a.symm

end SliceOscillations.Scalars.Prefix
