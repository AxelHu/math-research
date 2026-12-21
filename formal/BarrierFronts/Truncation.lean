import BarrierFronts.Correlation

/-!
# Two independent truncated displacements

No integrability hypothesis on the displacement is used at finite
width. Truncation supplies all finite moments used by this argument.
-/

namespace BarrierFronts

open Real MeasureTheory Set Filter

noncomputable section

structure Law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  X : Ω → ℝ
  measurable : Measurable X

namespace Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Law μ)

def cut (U : ℝ) (n : ℕ) (ω : Ω) := if |D.X ω| ≤ U then D.X ω ^ n else 0

def moment (U : ℝ) (n : ℕ) := ∫ ω, D.cut U n ω ∂μ

def variance (U : ℝ) := D.moment U 0 * D.moment U 2 - D.moment U 1 ^ 2

def distance (U : ℝ) (z : Ω × Ω) :=
  if |D.X z.1| ≤ U ∧ |D.X z.2| ≤ U then (D.X z.2 - D.X z.1)^2 else 0

def penalty (W U : ℝ) (z : Ω × Ω) :=
  1 - (π/(W+8*U))^2 / 2 * D.distance U z

def factor (W U : ℝ) := 1 - (π/(W+8*U))^2 * D.variance U

theorem distance_expansion (U : ℝ) :
    D.distance U = fun z ↦ D.cut U 0 z.1 * D.cut U 2 z.2 +
      D.cut U 2 z.1 * D.cut U 0 z.2 - 2 * (D.cut U 1 z.1 * D.cut U 1 z.2) := by
  funext z
  by_cases h : |D.X z.1| ≤ U <;> by_cases h' : |D.X z.2| ≤ U <;>
    simp [distance,cut,h,h']
  ring

theorem penalized (F : Test W) (hw : 0 < W) (U : ℝ) (z : Ω × Ω) :
    F.correlation (D.X z.2 - D.X z.1) ≤ D.penalty W U z * F.energy := by
  unfold penalty distance
  split
  next h =>
    apply F.correlation_small_shift hw
    linarith [abs_sub (D.X z.2) (D.X z.1),h.1,h.2]
  next =>
    rw [mul_zero,sub_zero,one_mul]
    exact (F.correlation_le hw _).trans (mul_le_of_le_one_left F.nonneg (cos_le_one _))

variable [IsProbabilityMeasure μ]

theorem cut_integrable (U : ℝ) (n : ℕ) : Integrable (D.cut U n) μ := by
  have hm : Measurable (D.cut U n) := Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp D.measurable) measurable_const)
    (D.measurable.pow_const n) measurable_const
  apply (integrable_const (|U| ^ n)).mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs,cut]
  split
  next h =>
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (le_abs_self _)) _
  next => simp

theorem distance_law (U : ℝ) :
    Integrable (D.distance U) (μ.prod μ) ∧
      (∫ z, D.distance U z ∂μ.prod μ) = 2 * D.variance U := by
  have h02 := (D.cut_integrable U 0).mul_prod (D.cut_integrable U 2)
  have h20 := (D.cut_integrable U 2).mul_prod (D.cut_integrable U 0)
  have h11 := (D.cut_integrable U 1).mul_prod (D.cut_integrable U 1)
  rw [D.distance_expansion]
  refine ⟨(h02.add h20).sub (h11.const_mul 2), ?_⟩
  have he := integral_sub (h02.add h20) (h11.const_mul 2)
  simp only [Pi.add_apply] at he
  rw [he,integral_add h02 h20,integral_const_mul, integral_prod_mul,
    integral_prod_mul,integral_prod_mul]
  unfold variance moment
  ring

theorem penalty_law (W U : ℝ) :
    Integrable (D.penalty W U) (μ.prod μ) ∧
      (∫ z, D.penalty W U z ∂μ.prod μ) = D.factor W U := by
  have hd := D.distance_law U
  refine ⟨(integrable_const (1:ℝ)).sub (hd.1.const_mul _),?_⟩
  unfold penalty factor
  rw [integral_sub (integrable_const _) (hd.1.const_mul _),integral_const_mul,hd.2]
  simp only [integral_const,probReal_univ,one_smul]
  ring

theorem factor_nonnegative {W U : ℝ} (hw : 0 < W) (hu : 0 ≤ U) :
    0 ≤ D.factor W U := by
  rw [← (D.penalty_law W U).2]
  apply integral_nonneg
  intro z
  change (0 : ℝ) ≤ _
  unfold penalty distance
  split
  next h =>
    have ha : |D.X z.2 - D.X z.1| ≤ 2*U := by
      linarith [abs_sub (D.X z.2) (D.X z.1),h.1,h.2]
    have hl : π * |D.X z.2 - D.X z.1| ≤ W+8*U := by
      linarith [mul_le_mul_of_nonneg_left ha pi_pos.le, mul_le_mul_of_nonneg_right pi_lt_four.le hu]
    have hb := (div_le_one (by positivity : 0 < W+8*U)).mpr hl
    have hs := pow_le_one₀ (by positivity) hb (n := 2)
    rw [div_pow,mul_pow,sq_abs, mul_div_right_comm] at hs
    rw [div_pow]
    linarith
  next => simp

end Law

end

end BarrierFronts
