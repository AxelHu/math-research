import CriticalAbsorption.Scale
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite marked corridors

The integral is taken under the actual independent product law.
The two marks at a single time, the displacement and the retention,
need not be independent.
-/

namespace CriticalAbsorption.Centered

open MeasureTheory Set Real Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Centered μ) (k : ℝ) (G : Mark μ)

/-- Weight of a path. The initial and all subsequent positions must
stay in the closed interval. Each used step contributes its own mark. -/
def pathWeight : (n : ℕ) → ℝ → (Fin n → Ω) → ℝ
  | 0, y, _ => if y ∈ Icc (0 : ℝ) π then 1 else 0
  | n+1, y, w => if y ∈ Icc (0 : ℝ) π then
      G.value (w 0) * pathWeight n (y + k * D.X (w 0)) (Fin.tail w)
    else 0

theorem path_bounds (n : ℕ) (y : ℝ) (w : Fin n → Ω) :
    D.pathWeight k G n y w ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing y with
  | zero => simp [pathWeight]; split <;> simp
  | succ n ih =>
    rw [pathWeight]
    split
    · have a := G.allowed (w 0)
      have b := ih (y + k * D.X (w 0)) (Fin.tail w)
      exact ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_right a.1 b.2).trans a.2⟩
    · exact ⟨le_rfl, zero_le_one⟩

theorem measurable_path {A : Type*} [MeasurableSpace A] (n : ℕ)
    {y : A → ℝ} (hy : Measurable y) {w : A → Fin n → Ω}
    (hw : ∀ i, Measurable fun a ↦ w a i) :
    Measurable fun a ↦ D.pathWeight k G n (y a) (w a) := by
  induction n generalizing y with
  | zero =>
    simp only [pathWeight]
    exact Measurable.ite (hy measurableSet_Icc) measurable_const measurable_const
  | succ n ih =>
    simp only [pathWeight]
    refine Measurable.ite (hy measurableSet_Icc) ((G.measurable.comp (hw 0)).mul ?_)
      measurable_const
    exact ih (hy.add (measurable_const.mul (D.measurable.comp (hw 0))))
      (w := fun a ↦ Fin.tail (w a)) (fun i ↦ hw i.succ)

abbrev productLaw (μ : Measure Ω) (n : ℕ) :=
  Measure.pi (fun _ : Fin n ↦ μ)

def corridor (n : ℕ) (y : ℝ) :=
  ∫ w, D.pathWeight k G n y w ∂productLaw μ n

variable [IsProbabilityMeasure μ]

theorem path_integrable (n : ℕ) (y : ℝ) :
    Integrable (D.pathWeight k G n y) (productLaw μ n) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (D.measurable_path k G n (w := id) (y := fun _ ↦ y) measurable_const
      (fun i ↦ measurable_pi_apply i)).aestronglyMeasurable
  · exact Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.path_bounds k G n y w).1]
      exact (D.path_bounds k G n y w).2

omit [IsProbabilityMeasure μ] in
theorem corridor_nonneg (n : ℕ) (y : ℝ) : 0 ≤ D.corridor k G n y :=
  integral_nonneg fun w ↦ (D.path_bounds k G n y w).1

/-- Fubini disintegration at the first step. Integrability of the outer
integrand is recorded explicitly for monotone comparison. -/
theorem corridor_step (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) π) :
    Integrable (fun z ↦ G.value z * D.corridor k G n (y + k * D.X z)) μ ∧
    D.corridor k G (n+1) y =
      ∫ z, G.value z * D.corridor k G n (y + k * D.X z) ∂μ := by
  let f : Ω × (Fin n → Ω) → ℝ :=
    fun wz ↦ G.value wz.1 * D.pathWeight k G n (y + k * D.X wz.1) wz.2
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm
  have hi := hs.integrable_comp_of_integrable (D.path_integrable k G (n+1) y)
  have he := hs.integral_comp' (D.pathWeight k G (n+1) y)
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq,
    pathWeight, if_pos hy, Fin.cons_zero, Fin.tail_cons] at hi he
  have hf : Integrable f (μ.prod (productLaw μ n)) := hi
  have hid (z : Ω) : (∫ w, f (z,w) ∂productLaw μ n) =
      G.value z * D.corridor k G n (y + k * D.X z) := by
    simp only [f, integral_const_mul, corridor]
  constructor
  · simp_rw [← hid]
    exact hf.integral_prod_left
  · simp_rw [← hid]
    rw [← integral_prod f hf]
    simp only [corridor, pathWeight, if_pos hy]
    exact he.symm

end

end CriticalAbsorption.Centered
