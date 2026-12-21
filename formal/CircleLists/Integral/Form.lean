import CircleLists.Integral.Density

/-! Integrating measurable forms and deleting a common denominator on a partition. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I Z : Type*} [Fintype I] [MeasurableSpace Z]
  {μ : Measure Z} {F : I → Z → ℂ} {d : Z → ℝ} {K : Z → I → I → ℝ}

structure Mask (K : Z → I → I → ℝ) : Prop where
  meas : ∀ i j, Measurable (fun z => K z i j)
  cap : ∀ z i j, ‖K z i j‖ ≤ 1

def coeff (d : Z → ℝ) (K : Z → I → I → ℝ) (F : I → Z → ℂ)
    (i j : I) (z : Z) : ℝ :=
  1 / d z * (K z i j * (F i z * conj (F j z)).re)

def entry (μ : Measure Z) (d : Z → ℝ) (K : Z → I → I → ℝ)
    (F : I → Z → ℂ) (i j : I) : ℝ :=
  ∫ z, coeff d K F i j z ∂μ

omit [Fintype I] in
theorem coeff_int (hF : ∀ i, Square μ (F i)) (hk : Mask K)
    (hd : Measurable d) (hu : ∀ z, 1 ≤ d z) (i j : I) :
    Integrable (coeff d K F i j) μ := by
  have h := ((hF i).re_cross (hF j)).bdd_mul (hk.meas i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hk.cap z i j)
  refine h.bdd_mul (hd.const_div 1).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (zero_le_one.trans (hu z)))]
  exact div_le_self zero_le_one (hu z)

def localForm (d : Z → ℝ) (K : Z → I → I → ℝ) (F : I → Z → ℂ) (z : Z) :=
  1 / d z * form (K z) (fun i => F i z)

omit [MeasurableSpace Z] in
theorem localForm_sum (d : Z → ℝ) (K : Z → I → I → ℝ) (F : I → Z → ℂ) (z : Z) :
    localForm d K F z = ∑ i, ∑ j, coeff d K F i j z := by
  simp only [localForm, form, coeff, mul_sum]

theorem form_int (hF : ∀ i, Square μ (F i)) (hk : Mask K)
    (hd : Measurable d) (hu : ∀ z, 1 ≤ d z) :
    Integrable (localForm d K F) μ := by
  rw [funext (localForm_sum d K F)]
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => coeff_int hF hk hd hu i j

theorem form_eq (hF : ∀ i, Square μ (F i)) (hk : Mask K)
    (hd : Measurable d) (hu : ∀ z, 1 ≤ d z) :
    (∫ z, localForm d K F z ∂μ) = ∑ i, ∑ j, entry μ d K F i j := by
  simp_rw [localForm_sum]
  rw [integral_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => coeff_int hF hk hd hu i j]
  exact sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => coeff_int hF hk hd hu i j

omit [Fintype I] in
theorem cell_mask (m : I → ℕ) : Mask (fun _ : Z => sameCell m) where
  meas _ _ := measurable_const
  cap z i j := by by_cases h : m i = m j <;> simp [sameCell, h]

theorem cell_drop (m : I → ℕ) (hF : ∀ i, Square μ (F i))
    (hd : Measurable d) (hu : ∀ z, 1 ≤ d z) :
    ∑ i, ∑ j, entry μ d (fun _ => sameCell m) F i j ≤
    ∑ i, ∑ j, entry μ (fun _ => 1) (fun _ => sameCell m) F i j := by
  have h1 (z : Z) : 1 ≤ (fun _ : Z => (1 : ℝ)) z := le_rfl
  rw [← form_eq hF (cell_mask m) hd hu, ← form_eq hF (cell_mask m) measurable_const h1]
  refine integral_mono (form_int hF (cell_mask m) hd hu)
    (form_int hF (cell_mask m) measurable_const h1) fun z => ?_
  simp only [localForm, div_one, one_mul]
  exact mul_le_of_le_one_left (cell_nonneg m _) (div_le_self zero_le_one (hu z))

end CircleLists.Integral
