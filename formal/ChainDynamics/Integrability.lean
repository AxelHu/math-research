import ChainDynamics.Lower
import ChainDynamics.Atoms

/-! One-step integrability propagation for submodular functions. The
integrability hypotheses are local to the input and two new images. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [Lattice X] [MeasurableSpace X]

namespace Operations

variable (op : Operations X) (μ : ProbabilityMeasure X)

theorem local_step {f : X → ℝ} (hs : Submodular f)
    (hi : Integrable f (μ : Measure X))
    (ha : Integrable f (((μ : Measure X).prod (μ : Measure X)).map fun z => z.1 ⊓ z.2))
    (hb : Integrable f (((μ : Measure X).prod (μ : Measure X)).map fun z => z.1 ⊔ z.2)) :
    Integrable f (op.uncross μ : Measure X) ∧
    (∫ x, f x ∂(op.uncross μ : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  let m : X × X → X := fun z => z.1 ⊓ z.2
  let j : X × X → X := fun z => z.1 ⊔ z.2
  have hm : AEMeasurable m ρ := op.meet.aemeasurable
  have hj : AEMeasurable j ρ := op.join.aemeasurable
  have h₁ : Integrable (fun z => f (m z)) ρ :=
    (integrable_map_measure ha.aestronglyMeasurable hm).mp ha
  have h₂ : Integrable (fun z => f (j z)) ρ :=
    (integrable_map_measure hb.aestronglyMeasurable hj).mp hb
  have h₃ := hi.comp_fst (μ : Measure X)
  have h₄ := hi.comp_snd (μ : Measure X)
  have hleft : Integrable (fun z => f (m z) + f (j z)) ρ := h₁.add h₂
  have hright : Integrable (fun z => f z.1 + f z.2) ρ := h₃.add h₄
  have hle := integral_mono hleft hright (fun z => hs z.1 z.2)
  rw [integral_add h₁ h₂, integral_add h₃ h₄] at hle
  dsimp only [ρ] at hle
  rw [integral_fun_fst, integral_fun_snd] at hle
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  change Integrable f ((1 / 2 : ℝ≥0∞) • (ρ.map m + ρ.map j)) ∧
    (∫ x, f x ∂(1 / 2 : ℝ≥0∞) • (ρ.map m + ρ.map j)) ≤ _
  constructor
  · exact (ha.add_measure hb).smul_measure (by finiteness)
  · rw [integral_smul_measure, integral_add_measure ha hb, integral_map hm ha.aestronglyMeasurable,
      integral_map hj hb.aestronglyMeasurable]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    linarith

theorem measurable_step {f : X → ℝ} {c : ℝ} (hf : Measurable f) (hs : Submodular f)
    (hl : ∀ x, c ≤ f x) (hi : Integrable f (μ : Measure X)) :
    Integrable f (op.uncross μ : Measure X) ∧
    (∫ x, f x ∂(op.uncross μ : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  have h : Integrable (fun z : X × X => ‖f z.1‖ + ‖f z.2‖ + ‖c‖) ρ :=
    ((hi.norm.comp_fst (μ : Measure X)).add (hi.norm.comp_snd (μ : Measure X))).add
      (integrable_const _)
  have hmap (G : X × X → X) (hG : Measurable G)
      (hu : ∀ z, f (G z) + c ≤ f z.1 + f z.2) : Integrable f (ρ.map G) := by
    apply (integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable).mpr
    refine h.mono' (hf.comp hG).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu z, hl (G z), le_abs_self (f z.1), le_abs_self (f z.2),
      neg_le_abs c, abs_nonneg (f z.1), abs_nonneg (f z.2)]
  apply op.local_step μ hs hi
  · apply hmap _ op.meet
    intro z
    linarith [hl (z.1 ⊔ z.2), hs z.1 z.2]
  · apply hmap _ op.join
    intro z
    linarith [hl (z.1 ⊓ z.2), hs z.1 z.2]

end Operations

theorem Dimension.integrable_iterates [OrderTop X] (D : Dimension X) (op : Operations X)
    (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f) (hs : Submodular f)
    (hi : Integrable f (μ : Measure X)) (n : ℕ) :
    Integrable f (op.iterate μ n : Measure X) ∧
    (∫ x, f x ∂(op.iterate μ n : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  obtain ⟨_, hl⟩ := D.submodular_lower_bound hs
  induction n with
  | zero => exact ⟨hi, le_rfl⟩
  | succ n ih =>
    rw [op.iterate_succ]
    obtain ⟨h₁, h₂⟩ := op.measurable_step _ hf hs hl ih.1
    exact ⟨h₁, h₂.trans ih.2⟩

end AnalyticSpectrum.Uncross
