import TwoIndicators.Raw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Reduction from arbitrary pairs of measurable tests on a finite measure
space. The two endpoints are allowed even when the common part is an atom.
-/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {T U E F : Set Ω} {l r h g p q : ℝ}

def rootNumerator (μ : Measure Ω) (p l r h g : ℝ) (T U : Set Ω) : ℝ :=
  ∫ ω, (l * T.indicator (fun _ => h) ω + r * U.indicator (fun _ => g) ω)^p⁻¹ ∂μ

theorem split_numerator (μ : Measure Ω) [IsFiniteMeasure μ] (hp : 0 < p)
    (hT : MeasurableSet T) (hU : MeasurableSet U) :
    rootNumerator μ p l r h g T U =
      (l*h)^p⁻¹ * μ.real (T \ U) + (r*g)^p⁻¹ * μ.real (U \ T) +
        (l*h + r*g)^p⁻¹ * μ.real (T ∩ U) := by
  have he : (fun ω => (l * T.indicator (fun _ => h) ω +
      r * U.indicator (fun _ => g) ω)^p⁻¹) =
      (fun ω => (T \ U).indicator (fun _ => (l*h)^p⁻¹) ω +
        (U \ T).indicator (fun _ => (r*g)^p⁻¹) ω +
        (T ∩ U).indicator (fun _ => (l*h+r*g)^p⁻¹) ω) := by
    funext ω
    by_cases ht : ω ∈ T <;> by_cases hu : ω ∈ U <;>
      simp [Set.indicator,ht,hu,Real.zero_rpow (inv_ne_zero hp.ne')]
  have hx := (integrable_const (μ := μ) ((l*h)^p⁻¹)).indicator (hT.diff hU)
  have hy := (integrable_const (μ := μ) ((r*g)^p⁻¹)).indicator (hU.diff hT)
  have hz := (integrable_const (μ := μ) ((l*h+r*g)^p⁻¹)).indicator (hT.inter hU)
  have hxyz := integral_add (hx.add hy) hz
  simp only [Pi.add_apply] at hxyz
  rw [rootNumerator,he,hxyz,integral_add hx hy,
    integral_indicator_const _ (hT.diff hU),integral_indicator_const _ (hU.diff hT),
    integral_indicator_const _ (hT.inter hU)]
  simp only [smul_eq_mul]
  ring

theorem numerator_identity (μ : Measure Ω) [IsFiniteMeasure μ] (hp : 0 < p)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hT : MeasurableSet T) (hU : MeasurableSet U) :
    rootNumerator μ p l r h g T U =
      mixture p (l^p⁻¹) (r^p⁻¹)
        (h^p⁻¹ * μ.real (T \ U)) (g^p⁻¹ * μ.real (U \ T))
        (h^p⁻¹ * μ.real (T ∩ U)) (g^p⁻¹ * μ.real (T ∩ U)) := by
  rw [split_numerator μ hp hT hU,mixture_identity hp hh hg measureReal_nonneg hl hr]

theorem split_masses (μ : Measure Ω) [IsFiniteMeasure μ]
    (hE : MeasurableSet E) (hET : E ⊆ T) (hFU : F ⊆ U) (hd : Disjoint E F) :
    ∃ t ∈ Icc (0:ℝ) 1, μ.real E ≤ μ.real (T \ U) + t * μ.real (T ∩ U) ∧
      μ.real F ≤ μ.real (U \ T) + (1-t) * μ.real (T ∩ U) := by
  let C := T ∩ U
  have h₁ : E ⊆ (T \ U) ∪ (C ∩ E) := by
    intro ω hω
    by_cases h : ω ∈ U
    · exact Or.inr ⟨⟨hET hω,h⟩,hω⟩
    · exact Or.inl ⟨hET hω,h⟩
  have h₂ : F ⊆ (U \ T) ∪ (C \ E) := by
    intro ω hω
    by_cases h : ω ∈ T
    · exact Or.inr ⟨⟨h,hFU hω⟩,fun he => Set.disjoint_left.mp hd he hω⟩
    · exact Or.inl ⟨hFU hω,h⟩
  have hx := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have hy := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  have hz := measureReal_diff_add_inter (μ := μ) (s := C) hE
  have hw : μ.real (C ∩ E) ≤ μ.real C := measureReal_mono inter_subset_left
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Icc (0:ℝ) 1, t * μ.real C = μ.real (C ∩ E) := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := C)) with h|h
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul]; exact le_antisymm measureReal_nonneg (hw.trans h.ge)⟩
    · exact ⟨_,⟨div_nonneg measureReal_nonneg h.le,(div_le_one h).mpr hw⟩,
        div_mul_cancel₀ _ h.ne'⟩
  refine ⟨t,ht,?_,?_⟩
  · change μ.real E ≤ μ.real (T \ U) + t * μ.real C
    rwa [he]
  change μ.real F ≤ μ.real (U \ T) + (1-t) * μ.real C
  rw [sub_mul,one_mul,he]
  linarith only [hy,hz]

end TwoIndicators
