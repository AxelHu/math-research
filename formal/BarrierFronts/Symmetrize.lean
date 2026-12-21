import BarrierFronts.Truncation

/-!
# Symmetrization and the killed averaging operator

We keep the input step law arbitrary, including entirely discrete
measures. All spatial integrations below are Lebesgue integrations.
-/

namespace BarrierFronts.Law

open Real MeasureTheory Set Filter

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ} (D : Law μ) (F : Test W)

def average (x : ℝ) := ∫ ω, F.f (x + D.X ω) ∂μ

def pair (z : Ω × Ω) (x : ℝ) := F.f (x+D.X z.1) * F.f (x+D.X z.2)

theorem average_bounds [IsProbabilityMeasure μ] (x : ℝ) :
    D.average F x ∈ Icc (0:ℝ) 1 := by
  unfold average
  constructor
  · exact integral_nonneg fun _ ↦ (F.bounds _).1
  · have h := integral_mono_of_nonneg (μ := μ) (f := fun ω ↦ F.f (x + D.X ω))
      (Eventually.of_forall fun _ ↦ (F.bounds _).1) (integrable_const (1:ℝ))
      (Eventually.of_forall fun _ ↦ (F.bounds _).2)
    simpa using h

theorem average_measurable [SFinite μ] : Measurable (D.average F) := by
  have hm : Measurable (fun z : ℝ × Ω ↦ F.f (z.1 + D.X z.2)) :=
    F.measurable.comp (measurable_fst.add (D.measurable.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

variable [IsProbabilityMeasure μ]

def killed : Test W where
  f x := if x ∈ Icc (0:ℝ) W then D.average F x else 0
  measurable := Measurable.ite measurableSet_Icc (D.average_measurable F) measurable_const
  bounds x := by
    split
    · exact D.average_bounds F x
    · exact ⟨le_rfl,zero_le_one⟩
  outside _ h := if_neg h

theorem pair_integrable :
    Integrable (Function.uncurry (D.pair F)) ((μ.prod μ).prod volume) := by
  let g : (Ω × Ω) × ℝ → ℝ := fun p ↦ F.f (p.2 + D.X p.1.1)
  have hg : Measurable g := F.measurable.comp
    (measurable_snd.add (D.measurable.comp (measurable_fst.comp measurable_fst)))
  have hg' : Integrable g ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z ↦ F.integrable_shift (D.X z.1), ?_⟩
    have he : (fun z : Ω × Ω ↦ ∫ x, ‖g (z,x)‖) = fun _ ↦ ∫ x, F.f x := by
      funext z
      simp only [g,Real.norm_eq_abs,abs_of_nonneg (F.bounds _).1]
      exact integral_add_right_eq_self F.f _
    rw [he]
    exact integrable_const _
  have hm : Measurable (Function.uncurry (D.pair F)) := hg.mul (F.measurable.comp
    (measurable_snd.add (D.measurable.comp (measurable_snd.comp measurable_fst))))
  apply hg'.mono' hm.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,pair,g,Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (F.bounds _).1 (F.bounds _).1)]
  exact mul_le_of_le_one_right (F.bounds _).1 (F.bounds _).2

theorem average_square :
    (∫ x, D.average F x ^ 2) =
      ∫ z, F.correlation (D.X z.2 - D.X z.1) ∂μ.prod μ := by
  have hin (x : ℝ) : (∫ z, D.pair F z x ∂μ.prod μ) = D.average F x ^ 2 := by
    rw [sq]
    exact integral_prod_mul (fun ω ↦ F.f (x + D.X ω)) (fun ω ↦ F.f (x + D.X ω))
  have hout (z : Ω × Ω) : (∫ x, D.pair F z x) =
      F.correlation (D.X z.2 - D.X z.1) := F.shift_identity (D.X z.1) (D.X z.2)
  have he := integral_integral_swap (D.pair_integrable F)
  simp_rw [hin,hout] at he
  exact he.symm

theorem average_square_integrable :
    Integrable (fun x ↦ D.average F x ^ 2) := by
  have he := (D.pair_integrable F).integral_prod_right
  have hin (x : ℝ) : (∫ z, Function.uncurry (D.pair F) (z,x) ∂μ.prod μ) =
      D.average F x ^ 2 := by
    rw [sq]
    exact integral_prod_mul (fun ω ↦ F.f (x+D.X ω)) (fun ω ↦ F.f (x+D.X ω))
  simp_rw [hin] at he
  exact he

/-- The exact finite-width energy inequality. -/
theorem energy_step (hw : 0 < W) (U : ℝ) :
    (D.killed F).energy ≤ D.factor W U * F.energy := by
  have hcut : (D.killed F).energy ≤ ∫ x, D.average F x ^ 2 := by
    apply integral_mono (D.killed F).integrable_sq (D.average_square_integrable F)
    intro x
    simp only [killed]
    split
    · exact le_rfl
    · simpa using sq_nonneg (D.average F x)
  apply le_trans hcut
  rw [D.average_square,← (D.penalty_law W U).2,← integral_mul_const]
  have hi := (D.pair_integrable F).integral_prod_left
  have hout (z : Ω × Ω) : (∫ x, Function.uncurry (D.pair F) (z,x)) =
      F.correlation (D.X z.2 - D.X z.1) := F.shift_identity (D.X z.1) (D.X z.2)
  simp_rw [hout] at hi
  exact integral_mono hi ((D.penalty_law W U).1.mul_const _) (D.penalized F hw U)

end

end BarrierFronts.Law
