import CutOverlaps.FractionMean

/-! Conditional second moments grow after refinement even on
events that were already known before refinement. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Cells Ω} {f : Ω → ℝ} {U E : Set Ω}

theorem Event.orthogonal (h : Y.Event E) (hf : Y.Known f) (r : Z.refines Y)
    (mU : MeasurableSet U) :
    (∫ x in E, f x * (fraction μ Z U x - fraction μ Y U x) ∂μ) = 0 := by
  have full := (h.known.mul hf).orthogonal (μ := μ) r mU
  rw [←integral_indicator h.measurable]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) full
  by_cases hx : x ∈ E <;> simp [bit,hx]

theorem Known.square (h : Y.Known f) : Y.Known (fun x => (f x)^2) := h.comp (·^2)

theorem Event.variance (h : Y.Event E) (hf : Y.Known f) (r : Z.refines Y)
    (mU : MeasurableSet U) :
    (∫ x in E, (fraction μ Z U x - f x)^2 ∂μ) =
      (∫ x in E, (fraction μ Y U x - f x)^2 ∂μ) +
        (∫ x in E, (fraction μ Z U x - fraction μ Y U x)^2 ∂μ) := by
  let g := fun x => fraction μ Y U x - f x
  let d := fun x => fraction μ Z U x - fraction μ Y U x
  have kg : Y.Known g := (fraction_known μ Y U).sub hf
  have kd : Z.Known d := (fraction_known μ Z U).sub ((fraction_known μ Y U).mono r)
  have eq (x : Ω) : (fraction μ Z U x - f x)^2 = (g x)^2 + (d x)^2 + (2*g x)*d x := by
    dsimp only [g,d]
    ring
  have orth : (∫ x in E, (2*g x)*d x ∂μ) = 0 :=
    h.orthogonal ((Known.const _ 2).mul kg) r mU
  have i₁ := (kg.square.integrable μ).integrableOn (s := E)
  have i₂ := (kd.square.integrable μ).integrableOn (s := E)
  have i₃ := ((((Known.const _ 2).mul kg).mono r).mul kd).integrable μ
  simp_rw [eq]
  rw [integral_add (show IntegrableOn (fun x => (g x)^2+(d x)^2) E μ from i₁.add i₂)
    i₃.integrableOn,integral_add i₁ i₂,orth,add_zero]

theorem fraction_difference (r : Z.refines Y) (mU : MeasurableSet U) :
    (∫ x, (fraction μ Z U x - fraction μ Y U x)^2 ∂μ) =
      (∫ x, (fraction μ Z U x)^2 ∂μ) - ∫ x, (fraction μ Y U x)^2 ∂μ := by
  have full : Y.Event univ := fun _ _ => subset_univ _
  have q := full.variance (μ := μ) (Known.const Y 0) r mU
  simp only [setIntegral_univ,sub_zero] at q
  linarith only [q]

end CutOverlaps.Cells
