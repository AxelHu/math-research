import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped Topology

/-!
# The two-radius lower mass test

Freeze a target and all remaining integration variables in a source cell. The variable
in U represents the solved translation multiplied by its amplitude. The outer test
uses `false` and the inner test uses `true`. The common ancestor indicator is `near`.
The thresholds of the two loss functions are absorbed in `erase` and `gate`.
-/

noncomputable section

namespace SmoothDeformations

/-- A single cell's data for one fixed choice of the remaining variables. -/
structure Trial (X U Y : Type*) where
  first : ℕ
  last : ℕ
  solution : X → U
  output : U → X → Y
  stage : ℕ → U → X → Y
  near : ℕ → X → X → ℝ
  cutoff : Bool → ℕ → ℝ → ℝ
  erase : ℕ → ℝ → ℝ
  gate : ℝ → ℝ
  jac : X → ℝ

variable {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
  [MetricSpace X] [MetricSpace U] [MetricSpace Y]

namespace Trial

variable (T : Trial X U Y) (μ : Measure X)

/-- The two tests use the same normalisation and the same ancestor in each row. -/
def pair (inner : Bool) (j : ℕ) (u : U) (x z : X) : ℝ :=
  T.near j x z * T.cutoff inner j (dist (T.stage j u x) (T.stage j u z))

def factor (inner : Bool) (j : ℕ) (u : U) (x : X) : ℝ :=
  1 - T.erase j (∫ z, T.pair inner j u x z ∂μ)

def weight (inner : Bool) (l : ℕ) (u : U) (x : X) : ℝ :=
  ∏ j ∈ Finset.Icc T.first l, T.factor μ inner j u x

def limitWeight (u : U) (x : X) : ℝ :=
  ⨅ l, T.weight μ true l u x

def outerMass (C : Set X) (u : U) : ℝ :=
  ∫ x in C, T.weight μ false T.last u x ∂μ

/-- The translation is solved afresh at the integration point, even inside the gate. -/
def charge (C : Set X) (x : X) : ℝ :=
  T.jac x * T.limitWeight μ (T.solution x) x *
    (1 - T.gate (T.outerMass μ C (T.solution x)))

/-- The regularity assumptions involve the raw maps and cutoffs only. -/
structure Regular : Prop where
  sol : Measurable T.solution
  jac : Measurable T.jac
  near : ∀ j, Measurable (fun p : X × X => T.near j p.1 p.2)
  stage : ∀ j, Measurable (fun p : U × X => T.stage j p.1 p.2)
  cutoff : ∀ i j, Measurable (T.cutoff i j)
  gate : Measurable T.gate
  near_unit : ∀ j x z, T.near j x z ∈ Set.Icc 0 1
  cutoff_unit : ∀ i j d, T.cutoff i j d ∈ Set.Icc 0 1
  erase_mono : ∀ j, Monotone (T.erase j)
  erase_unit : ∀ j d, T.erase j d ∈ Set.Icc 0 1
  gate_unit : ∀ d, T.gate d ∈ Set.Icc 0 1

/-- The source Lipschitz bound is required only with a solved translation held
fixed inside its own cell. The stage bound also covers test points outside it. -/
structure Geometry (C : Set X) (y : Y) (J a : ℝ) where
  diam : ℝ
  inv : ℝ
  lip : ℝ
  move : ℝ
  radius : ℕ → ℝ
  inv_nonneg : 0 ≤ inv
  lip_nonneg : 0 ≤ lip
  move_nonneg : 0 ≤ move
  small : ∀ x ∈ C, ∀ z ∈ C, dist x z ≤ diam
  solves : ∀ x ∈ C, T.output (T.solution x) x = y
  inverse : ∀ x ∈ C, ∀ u v, dist u v ≤ inv * dist (T.output u x) (T.output v x)
  source : ∀ x ∈ C, ∀ z ∈ C,
    dist (T.output (T.solution z) x) (T.output (T.solution z) z) ≤ lip * dist x z
  translates : ∀ j ∈ Finset.Icc T.first T.last, ∀ u v x,
    dist (T.stage j u x) (T.stage j v x) ≤ move * dist u v
  outer : ∀ j ∈ Finset.Icc T.first T.last, ∀ d, 0 < T.cutoff false j d → d ≤ 2 * radius j
  inner : ∀ j ∈ Finset.Icc T.first T.last, ∀ d,
    d ≤ 2 * radius j + 2 * (move * (inv * (lip * diam))) → T.cutoff true j d = 1
  jac_bound : ∀ x, T.jac x ∈ Set.Icc 0 J
  full : ∀ b, 2 * a ≤ b → T.gate b = 1

variable {T} {μ} {C : Set X} {y : Y} {J a : ℝ}

omit [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y] in
theorem Geometry.oscillation (H : T.Geometry C y J a) {x z : X} (hx : x ∈ C) (hz : z ∈ C) :
    dist (T.solution x) (T.solution z) ≤ H.inv * (H.lip * H.diam) := by
  apply (H.inverse x hx _ _).trans
  apply mul_le_mul_of_nonneg_left _ H.inv_nonneg
  rw [(H.solves x hx).trans (H.solves z hz).symm, dist_comm]
  exact (H.source x hx z hz).trans (mul_le_mul_of_nonneg_left (H.small x hx z hz) H.lip_nonneg)

theorem Geometry.pair_order (H : T.Geometry C y J a) (R : T.Regular)
    {x z : X} (hx : x ∈ C) (hz : z ∈ C)
    {j : ℕ} (hj : j ∈ Finset.Icc T.first T.last) (w : X) :
    T.pair false j (T.solution x) z w ≤ T.pair true j (T.solution z) z w := by
  apply mul_le_mul_of_nonneg_left _ (R.near_unit j z w).1
  by_cases hp : 0 < T.cutoff false j
      (dist (T.stage j (T.solution x) z) (T.stage j (T.solution x) w))
  · have hm (v : X) :
        dist (T.stage j (T.solution x) v) (T.stage j (T.solution z) v)
          ≤ H.move * (H.inv * (H.lip * H.diam)) :=
      (H.translates j hj _ _ v).trans (mul_le_mul_of_nonneg_left
        (H.oscillation hx hz) H.move_nonneg)
    have htri := dist_triangle4 (T.stage j (T.solution z) z) (T.stage j (T.solution x) z)
      (T.stage j (T.solution x) w) (T.stage j (T.solution z) w)
    rw [dist_comm (T.stage j (T.solution z) z) (T.stage j (T.solution x) z)] at htri
    rw [H.inner j hj _ (by linarith [hm z, hm w, H.outer j hj _ hp])]
    exact (R.cutoff_unit _ _ _).2
  · exact (le_of_not_gt hp).trans (R.cutoff_unit _ _ _).1

section TestProperties
omit [MetricSpace X] [MetricSpace U]

theorem Regular.pair_unit (R : T.Regular) (i j u x z) :
    T.pair i j u x z ∈ Set.Icc 0 1 := by
  obtain ⟨h₀, h₁⟩ := R.near_unit j x z
  have hc := R.cutoff_unit i j (dist (T.stage j u x) (T.stage j u z))
  exact ⟨mul_nonneg h₀ hc.1, (mul_le_of_le_one_right h₀ hc.2).trans h₁⟩

theorem Regular.factor_unit (R : T.Regular) (i j u x) :
    T.factor μ i j u x ∈ Set.Icc 0 1 := by
  have h := R.erase_unit j (∫ z, T.pair i j u x z ∂μ)
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

theorem Regular.weight_unit (R : T.Regular) (i l u x) :
    T.weight μ i l u x ∈ Set.Icc 0 1 :=
  ⟨Finset.prod_nonneg fun j _ => (R.factor_unit i j u x).1,
    Finset.prod_le_one (fun j _ => (R.factor_unit i j u x).1)
      (fun j _ => (R.factor_unit i j u x).2)⟩

theorem Regular.bounded (R : T.Regular) (u x) :
    BddBelow (Set.range fun n => T.weight μ true n u x) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (R.weight_unit true n u x).1⟩

/-- The infinite survival weight is the actual decreasing product limit. -/
theorem Regular.weight_tendsto (R : T.Regular) (u x) :
    Tendsto (fun n => T.weight μ true n u x) atTop (𝓝 (T.limitWeight μ u x)) := by
  refine tendsto_atTop_ciInf ?_ (R.bounded u x)
  intro m n hmn
  exact Finset.prod_le_prod_of_subset_of_le_one (Finset.Icc_subset_Icc le_rfl hmn)
    (fun j _ => (R.factor_unit true j u x).1) (fun j _ _ => (R.factor_unit true j u x).2)

theorem Regular.limit_unit (R : T.Regular) (u x) :
    T.limitWeight μ u x ∈ Set.Icc 0 1 :=
  ⟨le_ciInf fun n => (R.weight_unit true n u x).1,
    (ciInf_le (R.bounded u x) 0).trans (R.weight_unit true 0 u x).2⟩

variable [IsFiniteMeasure μ] [BorelSpace Y] [SecondCountableTopology Y]

theorem Regular.pair_measurable (R : T.Regular) (i j) :
    Measurable (fun p : (U × X) × X => T.pair i j p.1.1 p.1.2 p.2) := by
  have hm : Measurable (fun p : (U × X) × X => T.near j p.1.2 p.2) :=
    (R.near j).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h₁ : Measurable (fun p : (U × X) × X => T.stage j p.1.1 p.1.2) :=
    (R.stage j).comp measurable_fst
  have h₂ : Measurable (fun p : (U × X) × X => T.stage j p.1.1 p.2) :=
    (R.stage j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hm.mul ((R.cutoff i j).comp (h₁.dist h₂))

theorem Regular.pair_integrable (R : T.Regular) (i j u x) :
    Integrable (T.pair i j u x) μ := by
  have hm : Measurable (T.pair i j u x) :=
    (R.pair_measurable i j).comp ((measurable_const (a := (u, x))).prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_of_nonneg (R.pair_unit i j u x z).1]
  exact (R.pair_unit i j u x z).2

theorem Regular.weight_measurable (R : T.Regular) (i l) :
    Measurable (fun p : U × X => T.weight μ i l p.1 p.2) := by
  refine Finset.measurable_prod _ (f := fun j (p : U × X) => T.factor μ i j p.1 p.2) ?_
  intro j _
  apply measurable_const.sub
  apply (R.erase_mono j).measurable.comp
  exact ((R.pair_measurable i j).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem Regular.outer_integrable (R : T.Regular) (u) :
    IntegrableOn (T.weight μ false T.last u) C μ := by
  have hm : Measurable (T.weight μ false T.last u) :=
    (R.weight_measurable false T.last).comp ((measurable_const (a := u)).prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (R.weight_unit false T.last u x).1]
  exact (R.weight_unit false T.last u x).2

theorem Regular.charge_measurable (R : T.Regular) (C : Set X) :
    Measurable (T.charge μ C) := by
  have hm : Measurable (T.outerMass μ C) :=
    ((R.weight_measurable false T.last).stronglyMeasurable.integral_prod_right'
      (ν := μ.restrict C)).measurable
  have hi : Measurable (fun x => T.limitWeight μ (T.solution x) x) := by
    apply Measurable.iInf
    intro l
    exact (R.weight_measurable true l).comp (R.sol.prodMk measurable_id)
  exact (R.jac.mul hi).mul (measurable_const.sub (R.gate.comp (hm.comp R.sol)))

end TestProperties

variable [IsFiniteMeasure μ] [BorelSpace Y] [SecondCountableTopology Y]

/-- Compare a moving inner product to an outer product evaluated at one reference.
No assumption bounds the charge or the surviving mass on a cell. -/
theorem Geometry.compare (H : T.Geometry C y J a) (R : T.Regular)
    {x z : X} (hx : x ∈ C) (hz : z ∈ C) :
    T.limitWeight μ (T.solution z) z ≤ T.weight μ false T.last (T.solution x) z := by
  apply (ciInf_le (R.bounded (μ := μ) (T.solution z) z) T.last).trans
  apply Finset.prod_le_prod (fun j _ => (R.factor_unit _ _ _ _).1)
  intro j hj
  apply sub_le_sub_left
  apply R.erase_mono j
  exact integral_mono (R.pair_integrable _ _ _ _) (R.pair_integrable _ _ _ _)
    (fun w => H.pair_order R hx hz hj w)

omit [IsFiniteMeasure μ] [BorelSpace Y] [SecondCountableTopology Y] in
theorem Geometry.charge_bound (H : T.Geometry C y J a) (R : T.Regular) (x : X) :
    T.charge μ C x ∈ Set.Icc 0 J := by
  have hj := H.jac_bound x
  have hi := R.limit_unit (μ := μ) (T.solution x) x
  have hg := R.gate_unit (T.outerMass μ C (T.solution x))
  exact ⟨mul_nonneg (mul_nonneg hj.1 hi.1) (sub_nonneg.mpr hg.2),
    (mul_le_of_le_one_right (mul_nonneg hj.1 hi.1) (sub_le_self 1 hg.1)).trans
      ((mul_le_of_le_one_right hj.1 hi.2).trans hj.2)⟩

/-- At most twice the threshold times the Jacobian bound per cell, irrespective of
the cell's mass and of how often the solved translation hits a light cell. -/
theorem Geometry.cell_bound (H : T.Geometry C y J a) (R : T.Regular)
    (hC : MeasurableSet C) (hJ : 0 ≤ J) (ha : 0 ≤ a) :
    (∫ z in C, T.charge μ C z ∂μ) ≤ J * (2 * a) := by
  have hInt : IntegrableOn (T.charge μ C) C μ := by
    apply Integrable.of_bound (R.charge_measurable C).aestronglyMeasurable J
    filter_upwards with x
    have hc := H.charge_bound (μ := μ) R x
    rw [Real.norm_of_nonneg hc.1]
    exact hc.2
  by_cases href : ∃ x ∈ C, T.outerMass μ C (T.solution x) < 2 * a
  · obtain ⟨x, hx, hmass⟩ := href
    have hmaj (z : X) (hz : z ∈ C) :
        T.charge μ C z ≤ J * T.weight μ false T.last (T.solution x) z := by
      have hi := (R.limit_unit (μ := μ) (T.solution z) z).1
      have hj := H.jac_bound z
      exact (mul_le_of_le_one_right (mul_nonneg hj.1 hi)
        (sub_le_self 1 (R.gate_unit _).1)).trans
        (mul_le_mul hj.2 (H.compare R hx hz) hi hJ)
    have hb := setIntegral_mono_on hInt
      ((R.outer_integrable (μ := μ) (C := C) (T.solution x)).const_mul J) hC hmaj
    rw [integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hmass.le hJ)
  · have hz (z : X) (h : z ∈ C) : T.charge μ C z ≤ 0 := by
      have hmass : 2 * a ≤ T.outerMass μ C (T.solution z) :=
        le_of_not_gt fun e => href ⟨z, h, e⟩
      simp [charge, H.full _ hmass]
    have hb := setIntegral_mono_on hInt (integrable_const (0 : ℝ)) hC hz
    rw [integral_zero] at hb
    exact hb.trans (by positivity)

end Trial

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The conditional loss estimate. The remaining integration variables can be
parametrised separately for each cell. Only scalar measurability is needed across
these variables. The variable integrated out by the output equation is absent. -/
theorem light_cell_estimate
    (μ : Measure X) [IsFiniteMeasure μ] (P : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (cells : Finset ι) (C : ι → Set X)
    (T : ι → Ω → Trial X U Y) [BorelSpace Y] [SecondCountableTopology Y]
    (y : Y) (J a : ℝ) (hJ : 0 ≤ J) (ha : 0 ≤ a)
    (hC : ∀ i ∈ cells, MeasurableSet (C i))
    (hR : ∀ i ∈ cells, ∀ ω, (T i ω).Regular)
    (H : ∀ i ∈ cells, ∀ ω, (T i ω).Geometry (C i) y J a)
    (hmeas : ∀ i ∈ cells, Measurable (fun ω =>
      ∫ z in C i, (T i ω).charge μ (C i) z ∂μ)) :
    (∑ i ∈ cells, ∫ ω, ∫ z in C i, (T i ω).charge μ (C i) z ∂μ ∂P i)
      ≤ (cells.card : ℝ) * (J * (2 * a)) := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro i hi
  have hcell (ω : Ω) : (∫ z in C i, (T i ω).charge μ (C i) z ∂μ) ≤ J * (2 * a) :=
    (H i hi ω).cell_bound (hR i hi ω) (hC i hi) hJ ha
  have hInt : Integrable (fun ω => ∫ z in C i, (T i ω).charge μ (C i) z ∂μ) (P i) := by
    refine Integrable.of_bound (hmeas i hi).aestronglyMeasurable (J * (2 * a)) ?_
    filter_upwards with ω
    have hp : 0 ≤ ∫ z in C i, (T i ω).charge μ (C i) z ∂μ :=
      setIntegral_nonneg (hC i hi) fun z _ =>
        ((H i hi ω).charge_bound (hR i hi ω) z).1
    rw [Real.norm_of_nonneg hp]
    exact hcell ω
  have hb := integral_mono hInt (integrable_const (J * (2 * a))) hcell
  simpa only [integral_const, probReal_univ, one_smul] using hb

end SmoothDeformations
