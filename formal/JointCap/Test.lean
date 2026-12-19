import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import JointCap.ChargeMoment

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Measurable tests in the unit interval suffice for the density argument. -/
structure Test (V : Type*) [MeasurableSpace V] where
  val : V → ℝ
  measurable : Measurable val
  nonneg : ∀ x, 0 ≤ val x
  bounded : ∀ x, val x ≤ 1

namespace Test

variable {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W'] {q : ℝ}

def pull (f : Test W) {u : W' → W} (hu : Measurable u) : Test W' :=
  ⟨fun x => f.val (u x), f.measurable.comp hu, fun x => f.nonneg (u x), fun x => f.bounded (u x)⟩

def power (f : Test W) (hq : 0 ≤ q) : Test W :=
  ⟨fun x => f.val x ^ q, f.measurable.pow_const q, fun x => rpow_nonneg (f.nonneg x) _,
    fun x => Real.rpow_le_one (f.nonneg x) (f.bounded x) hq⟩

def avg (f : Test W) (μ : Measure W) := ∫ x, f.val x ∂μ

theorem integrable (f : Test W) (μ : Measure W) [IsFiniteMeasure μ] : Integrable f.val μ := by
  apply Integrable.of_bound f.measurable.aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    simpa only [norm_eq_abs, abs_of_nonneg (f.nonneg x)] using f.bounded x

theorem avg_nonneg (f : Test W) (μ : Measure W) : 0 ≤ f.avg μ :=
  integral_nonneg f.nonneg

theorem avg_mono (f : Test W) {μ ν : Measure W} [IsFiniteMeasure ν] (h : μ ≤ ν) :
    f.avg μ ≤ f.avg ν :=
  integral_mono_measure h (Eventually.of_forall f.nonneg) (f.integrable ν)

theorem avg_zero (f : Test W) {μ : Measure W} (h : ∀ᵐ x ∂μ, f.val x = 0) :
    f.avg μ = 0 := (integral_congr_ae h).trans (integral_zero W ℝ)

theorem jensen (f : Test W) {μ : Measure W} [IsProbabilityMeasure μ] (hq : 1 < q) :
    f.avg μ ^ q ≤ (f.power (zero_lt_one.trans hq).le).avg μ := by
  let m := f.avg μ
  rcases (f.avg_nonneg μ).eq_or_lt with he | he
  · rw [← he, Real.zero_rpow (zero_lt_one.trans hq).ne']
    exact avg_nonneg _ _
  let L := exp ((q - 1) * log m)
  let K := (q - 1) * L
  have tangent (x : W) : f.val x * L + K * (f.val x - m) ≤
      (f.power (zero_lt_one.trans hq).le).val x := by
    simpa [K, L, m, power] using
      (charge_tangent hq zero_lt_one zero_lt_one he (f.nonneg x))
  have h₁ := (f.integrable μ).mul_const L
  have h₂ : Integrable (fun x => K * (f.val x - m)) μ :=
    ((f.integrable μ).sub (integrable_const m)).const_mul K
  have hi := integral_mono (h₁.add h₂) ((f.power (zero_lt_one.trans hq).le).integrable μ) tangent
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂, integral_mul_const, integral_const_mul,
    integral_sub (f.integrable μ) (integrable_const m), integral_const, probReal_univ,
    one_smul] at hi
  change m * L + K * (m - m) ≤ _ at hi
  rw [sub_self, mul_zero, add_zero] at hi
  exact (grid_mass_power he q).symm.le.trans hi

end Test

end JointCap
