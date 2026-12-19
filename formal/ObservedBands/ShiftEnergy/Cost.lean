import ObservedBands.ShiftEnergy.Square

/-! A trivial finite bound allows taking a supremum over all
unit weights before any quantitative estimate is known. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
  {ν : Measure V} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Set V} {L : Ω → V} {D : ℝ} {f : V → ℂ}

def Cost (ν : Measure V) (μ : Measure Ω) (E : Set V) (L : Ω → V) (f : V → ℂ) :=
  ∫ t, (height ν E f (L t))^2 ∂μ

def maxCost (ν : Measure V) (μ : Measure Ω) (E : Set V) (L : Ω → V) :=
  sSup (Cost ν μ E L '' {f | Good ν f})

def FixedEstimate (ν : Measure V) (μ : Measure Ω) (L : Ω → V) (D : ℝ) : Prop :=
  ∀ f, Good ν f → (∫ t, ‖transform ν f (L t)‖^2 ∂μ)≤D

theorem integrable_sq (hL : Measurable L) (hf : Good ν f) :
    Integrable (fun t => ‖transform ν f (L t)‖^2) μ := by
  have hm := (hf.continuous.measurable.comp hL).norm.pow_const 2
  refine ⟨hm.aestronglyMeasurable,HasFiniteIntegral.of_bounded
    (C:=(ν.real Set.univ)^2) (Eventually.of_forall fun t => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf.uniform _) 2

theorem fixed_shift (hL : Measurable L) (hf : Good ν f)
    (hD : FixedEstimate ν μ L D) (v : V) :
    SquareBound μ (fun t => ‖transform ν f (L t+v)‖) D := by
  simp_rw [transform_shift ν f v]
  exact ⟨integrable_sq hL (hf.modulate v),hD _ (hf.modulate v)⟩

theorem integrable_height (hL : Measurable L) (hf : Good ν f)
    (hc : IsCompact E) (he : E.Nonempty) :
    Integrable (fun t => (height ν E f (L t))^2) μ := by
  have hm := ((height_continuous hf hc).measurable.comp hL).pow_const 2
  refine ⟨hm.aestronglyMeasurable,HasFiniteIntegral.of_bounded
    (C:=(ν.real Set.univ)^2) (Eventually.of_forall fun t => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (height_nonneg hf he _) (height_le hf he _) 2

omit [BorelSpace V] in
theorem bounded_cost (L : Ω → V) (he : E.Nonempty) (ν : Measure V) [IsFiniteMeasure ν]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove (Cost ν μ E L '' {f | Good ν f}) := by
  refine ⟨(ν.real Set.univ)^2*μ.real Set.univ,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  change Good ν g at hg
  have h : ∀ᵐ t ∂μ, ‖(height ν E g (L t))^2‖ ≤ (ν.real Set.univ)^2 :=
    Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (height_nonneg hg he _) (height_le hg he _) 2
  exact (le_abs_self _).trans (by rw [←Real.norm_eq_abs]; exact norm_integral_le_of_norm_le_const h)

theorem height_cost (μ : Measure Ω) [IsFiniteMeasure μ] (hL : Measurable L)
    (hf : Good ν f) (hc : IsCompact E) (he : E.Nonempty) :
    SquareBound μ (fun t => height ν E f (L t)) (maxCost ν μ E L) := by
  exact ⟨integrable_height hL hf hc he,le_csSup (bounded_cost L he ν μ) ⟨f,hf,rfl⟩⟩

end ShiftEnergy
