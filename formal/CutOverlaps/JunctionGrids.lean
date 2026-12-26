import CutOverlaps.JunctionReduction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Pointwise exactness controls the sampled grids away from events
of vanishing mass. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

def bad (μ : Measure E) (D a t : ℝ) :=
  {x | radiusCost μ (3 * width E) t x / t ≤ D-a ∨ D+a ≤ radiusCost μ 1 t x / t}

omit [IsProbabilityMeasure μ] in
theorem bad_m (μ : Measure E) [IsFiniteMeasure μ] (D a t : ℝ) : MeasurableSet (bad μ D a t) :=
  (measurableSet_le ((radius_m μ _ _).div_const t) measurable_const).union
    (measurableSet_le measurable_const ((radius_m μ _ _).div_const t))

theorem bad_vanishes (h : Ball.Exact μ D) (pa : 0 < a) :
    Tendsto (fun t => μ.real (bad μ D a t)) atTop (𝓝 0) := by
  let g t := (bad μ D a t).indicator (fun _ => (1:ℝ))
  have m (t) : Measurable (g t) := measurable_const.indicator (bad_m _ _ _ _)
  have b (t x) : ‖g t x‖ ≤ 1 := by
    unfold g
    by_cases e : x ∈ bad μ D a t <;> simp [e]
  have l : ∀ᵐ x ∂μ, Tendsto (fun t => g t x) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(radius_limit hx (show 0 < 3 * width E by
      exact mul_pos (by norm_num) (width_pos E))).eventually_const_lt (sub_lt_self _ pa),
      (radius_limit hx one_pos).eventually_lt_const (lt_add_of_pos_right _ pa)] with t lo hi
    exact (indicator_of_notMem (show x ∉ bad μ D a t from
      not_or.mpr ⟨lo.not_ge,hi.not_ge⟩) _).symm
  have z := tendsto_integral_filter_of_dominated_convergence (F := g) (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => (m t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (b t)) (integrable_const _) l
  rw [integral_zero] at z
  apply z.congr'
  filter_upwards with t
  unfold g
  rw [integral_indicator (bad_m _ _ _ _),setIntegral_const,smul_eq_mul,mul_one]

theorem good (pt : 0 < t) :
    ∀ᵐ x ∂μ.restrict (bad μ D a t)ᶜ,
      |cost μ t x / t - D| ≤ a + penalty μ t x / t := by
  filter_upwards [ae_restrict_of_ae (live μ (cell E t)),
    ae_restrict_of_ae Measure.support_mem_ae,ae_restrict_mem (bad_m μ D a t).compl]
    with x hx sx bx
  have r := sandwich sx hx
  have q : ¬(radiusCost μ (3 * width E) t x / t ≤ D-a ∨
      D+a ≤ radiusCost μ 1 t x / t) := bx
  obtain ⟨l,u⟩ := not_or.mp q
  have y := div_le_div_of_nonneg_right r.2 pt.le
  rw [add_div] at y
  rw [abs_le]
  exact ⟨by linarith only [l,div_le_div_of_nonneg_right r.1 pt.le,
    div_nonneg (penalty_nn μ t x) pt.le],by linarith only [u,y]⟩

end Mesh

end CutOverlaps.History.Junction
end

/-! L1 convergence of the normalized grid information. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

def variation (μ : Measure E) (D t : ℝ) := ∫ x, |cost μ t x / t - D| ∂μ

theorem variation_bound (bd : Bounded μ R) (pa : 0 < a) (pt : 0 < t) :
    variation μ D t ≤
      (∫ x in bad μ D a t, cost μ t x ∂μ) / t +
      μ.real (bad μ D a t) * |D| + (a + (offsets E).card / t) := by
  let q := fun x => |cost μ t x / t - D|
  have c := bd.finite t
  have i : Integrable q μ := ((c.div_const _).sub (integrable_const _)).abs
  have j := (expected μ t).1
  unfold variation
  change (∫ x, q x ∂μ) ≤ _
  rw [←integral_add_compl (bad_m μ D a t) i]
  apply add_le_add
  · have e (x) : q x ≤ cost μ t x / t + |D| := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (div_nonneg (cost_nn μ t x) pt.le)]
    refine (integral_mono i.restrict ((c.restrict.div_const _).add (integrable_const _))
      e).trans ?_
    rw [integral_add' (c.restrict.div_const _) (integrable_const _),integral_div,
      setIntegral_const,smul_eq_mul]
  have h := integral_mono_ae i.restrict ((integrable_const _).add (j.restrict.div_const _))
    (good (μ := μ) (a := a) (D := D) pt)
  have l := h.trans (setIntegral_le_integral ((integrable_const _).add (j.div_const _))
    (Eventually.of_forall fun x => add_nonneg pa.le (div_nonneg (penalty_nn μ t x) pt.le)))
  rw [integral_add' (integrable_const _) (j.div_const _),integral_const,probReal_univ,
    one_smul,integral_div] at l
  exact l.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (expected μ t).2 pt.le))

theorem variation_limit (bd : Bounded μ R) (h : Ball.Exact μ D) :
    Tendsto (variation μ D) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ lo => Eventually.of_forall fun _ =>
    lo.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro b pb
  have v := bad_vanishes h (half_pos pb)
  have l := ((selected_limit bd (bad_m μ D (b/2)) v).add (v.mul_const |D|)).add
    (((tendsto_const_nhds (x := ((offsets E).card:ℝ))).div_atTop
      (tendsto_id (x := atTop))).const_add (b/2))
  rw [zero_mul,zero_add,zero_add,add_zero] at l
  filter_upwards [l.eventually_lt_const (half_lt_self pb),eventually_gt_atTop (0:ℝ)]
    with t lt pt
  exact (variation_bound bd (half_pos pb) pt).trans_lt lt

end Mesh

end CutOverlaps.History.Junction
end

/-! Cross entropy on bounded grids. This yields a quantitative
uniform estimate for all laws dominated by a fixed multiple of the
reference probability. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

variable {ν : Measure E} [IsProbabilityMeasure ν] {C : ℝ}

theorem cross (bd : Bounded μ R) (pc : 1 ≤ C) (le : ν ≤ ENNReal.ofReal C • μ) (t : ℝ) :
    (∫ x, cost μ t x ∂ν) - Real.log C ≤ H ν t ∧ H ν t ≤ ∫ x, cost μ t x ∂ν := by
  have p : 0 < C := zero_lt_one.trans_le pc
  have ac : ν ≪ μ := (Measure.absolutelyContinuous_of_le le).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have q : Bounded ν R := ⟨bd.1,ac.ae_le bd.2⟩
  have i : Integrable (cost μ t) ν :=
    ((bd.finite t).smul_measure ENNReal.ofReal_ne_top).mono_measure le
  constructor
  · rw [←mean_cost]
    have r : ∀ᵐ x ∂ν, cost μ t x ≤ cost ν t x + Real.log C := by
      filter_upwards [live ν (cell E t),ac.ae_le (live μ (cell E t))] with x hx px
      let U := (cell E t).fibre (cell E t x)
      have a : ν U ≤ (ENNReal.ofReal C • μ) U := le U
      rw [Measure.smul_apply,smul_eq_mul] at a
      have b := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) a
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le] at b
      have z := Real.log_le_log hx b
      rw [Real.log_mul p.ne' (show (μ U).toReal ≠ 0 from px.ne')] at z
      unfold cost info bits
      rw [div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
      change -Real.log (μ U).toReal ≤ -Real.log (ν U).toReal + _
      change Real.log (ν U).toReal ≤ _ at z
      linarith only [z]
    have u := integral_mono_ae i ((q.finite t).add (integrable_const _)) r
    rw [integral_add' (q.finite t) (integrable_const _),integral_const,probReal_univ,
      one_smul] at u
    exact sub_le_iff_le_add.mpr u
  have it : Integrable (info μ (cell E t)) ν :=
    ((show Integrable _ _ from (grid_bound bd.1 bd.2 t).1).smul_measure
      ENNReal.ofReal_ne_top).mono_measure le
  have ok : ∀ᵐ x ∂ν, 0 < mass μ (cell E t) (cell E t x) := ac.ae_le (live μ (cell E t))
  have u := predict (μ := ν) (X := cell E t) (nn μ (cell E t)) (total μ (cell E t))
    it (ok.mono fun _ h => ⟨h,rfl⟩)
  unfold cost
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right u.2 log_two_pos.le

theorem uniform_bound (bd : Bounded μ R) (pc : 1 ≤ C) (le : ν ≤ ENNReal.ofReal C • μ)
    (D : ℝ) (pt : 0 < t) :
    |H ν t / t - D| ≤ C * variation μ D t + Real.log C / t := by
  let f := fun x => cost μ t x / t - D
  have i : Integrable f μ := ((bd.finite t).div_const t).sub (integrable_const _)
  have j : Integrable (cost μ t) ν :=
    ((bd.finite t).smul_measure ENNReal.ofReal_ne_top).mono_measure le
  have q := integral_mono_measure le (Eventually.of_forall fun x => abs_nonneg (f x))
    (i.abs.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (zero_le_one.trans pc),smul_eq_mul] at q
  have h := norm_integral_le_integral_norm (μ := ν) f
  simp only [Real.norm_eq_abs] at h
  have a := h.trans q
  unfold f at a
  rw [integral_sub (j.div_const _) (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_div] at a
  obtain ⟨b,c⟩ := cross bd pc le t
  have z := div_le_div_of_nonneg_right b pt.le
  rw [sub_div] at z
  rw [abs_sub_le_iff] at a ⊢
  unfold variation
  constructor
  · linarith only [a.1,div_le_div_of_nonneg_right c pt.le,
      div_nonneg (Real.log_nonneg pc) pt.le]
  linarith only [a.2,z]

end Mesh

end CutOverlaps.History.Junction
end

/-! Information and entropy of exact dimensional bounded laws on
every real scale. The constants for the dominated family are uniform. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

theorem entropy_rate (bd : Bounded μ R) (h : Ball.Exact μ D) :
    Tendsto (fun t => H μ t / t) atTop (𝓝 D) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (variation_limit bd h)
  have q := norm_integral_le_integral_norm (μ := μ) (fun x => cost μ t x / t - D)
  rw [integral_sub ((bd.finite t).div_const _) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_div,mean_cost] at q
  simpa only [Real.norm_eq_abs] using q

theorem uniform_rate (bd : Bounded μ R) (h : Ball.Exact μ D) {C : ℝ} (pc : 1 ≤ C)
    {ε : ℝ} (e : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ ν : Measure E, IsProbabilityMeasure ν →
    ν ≤ ENNReal.ofReal C • μ → |H ν t / t - D| < ε := by
  have l := ((variation_limit bd h).const_mul C).add
    ((tendsto_const_nhds (x := Real.log C)).div_atTop (tendsto_id (x := atTop)))
  rw [mul_zero,add_zero] at l
  filter_upwards [l.eventually_lt_const e,eventually_gt_atTop (0:ℝ)] with t ht pt
  intro ν hν le
  exact (uniform_bound bd pc le D pt).trans_lt ht

theorem H_nonneg (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) : 0 ≤ H μ t := by
  rw [←mean_cost]
  exact integral_nonneg (cost_nn μ t)

theorem estimate (bd : Bounded μ R) (ht : 1 ≤ t) :
    H μ t / t ≤ overhead E R + finrank ℝ E := by
  have z : 0 ≤ overhead E R := by
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    have a := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      (width_pos E).le) bd.1
    linarith only [a]
  have p := zero_lt_one.trans_le ht
  have u := (grid_bound bd.1 bd.2 t).2
  rw [max_eq_left p.le] at u
  exact (div_le_iff₀ p).mpr (u.trans (by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right z ht) le_rfl))

end Mesh

end CutOverlaps.History.Junction
end

/-! Measurability and convergence in mean of grid entropy for an
arbitrary conditional family on a common bounded set. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {D R t a : ℝ} {x : E}
open Report Metric

open ProbabilityTheory
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel Z E) [IsMarkovKernel κ]

theorem entropy_m (t : ℝ) : Measurable (fun z => H (κ z) t) := by
  let B := cell E t
  have m : Measurable (fun u : Z × E => info (κ u.1) B u.2) :=
    Conditional.select_m (B.pull (measurable_snd (α := Z)))
      (fun i => (((κ.measurable_coe (B.fibre_m i)).comp measurable_fst).ennreal_toReal.log.neg).div_const _)
  exact (m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.mul_const _

theorem entropy_mean (bd : ∀ᵐ z ∂ν, Bounded (κ z) R)
    (h : ∀ᵐ z ∂ν, Ball.Exact (κ z) D) :
    Tendsto (fun t => ∫ z, |H (κ z) t / t - D| ∂ν) atTop (𝓝 0) := by
  let f := fun t z => |H (κ z) t / t - D|
  have m (t : ℝ) : Measurable (f t) :=
    continuous_abs.measurable.comp (((entropy_m κ t).div_const t).sub_const D)
  have l : ∀ᵐ z ∂ν, Tendsto (fun t => f t z) atTop (𝓝 0) := by
    filter_upwards [bd,h] with z bz hz
    have a := ((entropy_rate bz hz).sub_const D).abs
    rw [sub_self,abs_zero] at a
    exact a
  have b : ∀ᶠ t in atTop, ∀ᵐ z ∂ν,
      ‖f t z‖ ≤ overhead E R + finrank ℝ E + |D| := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    filter_upwards [bd] with z bz
    unfold f
    rw [Real.norm_eq_abs,abs_abs]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (div_nonneg (H_nonneg _ _) (zero_le_one.trans ht))]
    exact add_le_add (estimate bz ht) le_rfl
  have q := tendsto_integral_filter_of_dominated_convergence (F := f)
    (fun _ => overhead E R + finrank ℝ E + |D|)
    (Eventually.of_forall fun t => (m t).aestronglyMeasurable) b (integrable_const _) l
  rw [integral_zero] at q
  exact q

end Mesh

end CutOverlaps.History.Junction
end

/-! The conditional point laws over the raw past have the same
dimension as the unconditional point, with convergence of the grid
entropies both almost surely and in mean. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

def conditioned (p : Law A) (F : Path A → E) := (Slice.posterior p.μ past).map F

variable {p} (d : IntegrableWords p S)
include d

theorem on_past :
    ∀ᵐ z ∂p.μ.map past, Ball.Hausdorff (conditioned p F z) (dimension p h) := by
  letI := upgradeStandardBorel (Stream A)
  let K := Conditional.given p.μ past_m
  have e := K.update (rows p (zero S)) (a := fun _ => ())
    (fun _ => by simp) (fun _ _ => by simp [signal])
  have q := sample h (zero S) d (fun _ _ _ => rfl)
  rw [show dimension p (zero S) = 0 by simp [dimension],sub_zero] at q
  apply Density.posterior_dimension past_m h.measurable
  filter_upwards [e,q] with x hx sx
  have a : K.row x = (rows p (zero S)).row x := by simpa using hx
  change Ball.Dyadic ((K.row x).map F) _ _
  rw [a]
  exact sx

theorem past_grid :
    (∀ᵐ z ∂p.μ.map past, Tendsto (fun t => Mesh.H (conditioned p F z) t / t)
      atTop (𝓝 (dimension p h))) ∧
    Tendsto (fun t => ∫ z, |Mesh.H (conditioned p F z) t / t - dimension p h|
      ∂p.μ.map past) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (p.μ.map past) :=
    Measure.isProbabilityMeasure_map past_m.aemeasurable
  haveI : IsMarkovKernel (conditioned p F) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ h.measurable
  obtain ⟨x⟩ := (inferInstance : Nonempty (Path A))
  obtain ⟨R,pos,b⟩ := h.bound
  have bd (z) : Mesh.Bounded (conditioned p F z) (R + ‖F x‖) := by
    refine ⟨add_nonneg pos.le (norm_nonneg _),?_⟩
    unfold conditioned
    rw [ProbabilityTheory.Kernel.map_apply _ h.measurable]
    refine (ae_map_iff h.measurable.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr ?_
    refine ae_of_all _ fun y => ?_
    change ‖F y‖ ≤ _
    rw [←dist_zero_right,←dist_zero_right]
    exact (dist_triangle (F y) (F x) 0).trans (add_le_add (b y x) le_rfl)
  have e := on_past h d
  exact ⟨e.mono fun z hz => Mesh.entropy_rate (bd z) hz.pointwise,
    Mesh.entropy_mean (conditioned p F) (ae_of_all _ bd) (e.mono fun _ hz => hz.pointwise)⟩

end MetricFactor

end CutOverlaps.History.Junction
end

/-! The entropy of an observation of a point can be charged to
a supplementary report at the mutual information price. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

variable [Countable J] [Nonempty Ω] [StandardBorelSpace Ω] (T : Report Ω J)

theorem observe (c : Report.FiniteCost μ R) (t : Report.FiniteCost μ T)
    (f : ∀ x y, U x = U y → T x = T y) :
    Report.H μ T + K.entropy R ≤ Report.H μ (R.pair T) := by
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  letI := upgradeStandardBorel J
  let M := given μ (T.measurable id)
  have a := (plain μ).chain M R T c t (fun _ _ => by simp)
  have le : K.entropy R ≤ M.entropy R := by
    refine K.refine M _ c ?_
    filter_upwards [K.fibre] with x hx
    exact hx.mono fun y hy => f _ _ hy
  exact (add_le_add le_rfl le).trans a.ge

end Conditional

end CutOverlaps.History.Junction
end

/-! Predicting a fine label from the word and an arbitrary coarse
label of the shifted point. A change of orientation of the suffix
costs no extra precision. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

open Mesh

omit [BorelSpace E] in
theorem step_word (inv : ∀ a, direction (S.f a) V = V) (w : List A) (x y : E) :
    dist (proj V (points S.f w x)) (proj V (points S.f w y)) =
      Trip.factor S.ρ w * dist (proj V x) (proj V y) := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons a w ih =>
    change dist (proj V (S.f a (points S.f w x))) (proj V (S.f a (points S.f w y))) =
      (S.ρ a * Trip.factor S.ρ w) * _
    rw [S.projected_step a (inv a),ih,mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
theorem projected_bound (V : Submodule ℝ E) (x y : E) :
    dist (proj V x) (proj V y) ≤ dist (proj V x) y := by
  have e : proj V (proj V x) = proj V x := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact Vᗮ.starProjection_apply_mem _
  have b := projection_bound V (proj V x - y)
  rwa [map_sub,e,←dist_eq_norm,←dist_eq_norm] at b

def room_error (S : Similarities A E) (b : ℝ) (w : List A) :=
  max (b + Real.log (Trip.factor S.ρ w)) 0

omit [BorelSpace E] in
theorem closure (S : Similarities A E) (u b : ℝ) (w : List A) :
    Trip.factor S.ρ w * (Mesh.width E * Real.exp (-u)) ≤
      Mesh.width E * Real.exp (S.room_error b w) * Real.exp (-(u+b)) := by
  have h := Trip.factor_pos S.pos w
  have e : Trip.factor S.ρ w * (Mesh.width E * Real.exp (-u)) =
      Mesh.width E * Real.exp (b + Real.log (Trip.factor S.ρ w)) * Real.exp (-(u+b)) := by
    rw [mul_assoc,←Real.exp_add,
      show b + Real.log (Trip.factor S.ρ w) + -(u+b) =
        Real.log (Trip.factor S.ρ w) + -u by ring,
      Real.exp_add,Real.exp_log h]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_left _ _))
      (width_pos E).le) (Real.exp_pos _).le

omit [BorelSpace E] in
theorem forecast (v : S.stable p V) (u b : ℝ) (n : ℕ) (x : Path A) :
    dist (S.project V x) (proj V (points S.f (chunk n x)
      (Mesh.center u (Mesh.key u (S.project V (shift n x)))))) ≤
    Mesh.width E * Real.exp (S.room_error b (chunk n x)) * Real.exp (-(u+b)) := by
  unfold project
  rw [S.code.iterate x n,step_word v.2]
  exact (mul_le_mul_of_nonneg_left ((projected_bound _ _ _).trans (close _ _))
    (Trip.factor_pos S.pos _).le).trans (S.closure u b _)

end Similarities

end CutOverlaps.History.Junction
end

/-! First-moment and boundedness data for the projected grids. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

omit [Nonempty A] [Countable A] [MeasurableSingletonClass A] in
theorem mesh_support (V : Submodule ℝ E) :
    ∃ R, Mesh.Bounded ((S.measure p).map (proj V)) R := by
  obtain ⟨R,r,h⟩ := d.bounded
  refine ⟨R,r.le,?_⟩
  rw [Similarities.measure,Measure.map_map (proj V).continuous.measurable S.measurable]
  refine (ae_map_iff (S.project_m V).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr ?_
  exact ae_of_all _ fun x => (projection_bound V _).trans (h x)

theorem grid_rate (v : S.stable p V) :
    Tendsto (fun t => Mesh.H ((S.measure p).map (proj V)) t / t) atTop (𝓝 (S.D p V)) := by
  obtain ⟨R,h⟩ := d.mesh_support V
  haveI : IsProbabilityMeasure ((S.measure p).map (proj V)) :=
    Measure.isProbabilityMeasure_map (proj V).continuous.measurable.aemeasurable
  exact Mesh.entropy_rate h (d.projected v).pointwise

omit d [Nonempty A] [MeasurableSingletonClass A] [Countable A] in
theorem path_grid (p : Law A) (S : Similarities A E) (V : Submodule ℝ E) (t : ℝ) :
    Report.H p.μ (Mesh.read (S.project_m V) t) * Real.log 2 =
      Mesh.H ((S.measure p).map (proj V)) t := by
  have e : MeasurePreserving (S.project V) p.μ ((S.measure p).map (proj V)) :=
    ⟨S.project_m _,(Measure.map_map (proj V).continuous.measurable S.measurable).symm⟩
  exact congrArg (fun b => b * Real.log 2) (Report.h_pull e (Mesh.cell E t))

omit [Nonempty A] [Countable A] [MeasurableSingletonClass A] in
theorem grid_finite (V : Submodule ℝ E) (t : ℝ) :
    FiniteCost p.μ (Mesh.read (S.project_m V) t) := by
  have e : MeasurePreserving (S.project V) p.μ ((S.measure p).map (proj V)) :=
    ⟨S.project_m _,(Measure.map_map (proj V).continuous.measurable S.measurable).symm⟩
  obtain ⟨R,h⟩ := d.mesh_support V
  haveI : IsProbabilityMeasure ((S.measure p).map (proj V)) :=
    Measure.isProbabilityMeasure_map (proj V).continuous.measurable.aemeasurable
  exact Report.cost_pull e (grid_bound h.1 h.2 t).1

omit d [Nonempty A] [MeasurableSingletonClass A] [Countable A] [BorelSpace E]
    [FiniteDimensional ℝ E] in
theorem word_loss (S : Similarities A E) (n : ℕ) (x : Path A) :
    -Real.log (Trip.factor S.ρ (chunk n x)) = Drift.total (shift 1) S.loss n x := by
  simpa [Similarities.depth,Similarities.radius] using S.log_depth one_pos n x

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem total_loss (n : ℕ) : Integrable (Drift.total (shift 1) S.loss n) p.μ :=
  Drift.total_integrable p.erg.toMeasurePreserving d.clock _

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem room_integrable (n : ℕ) (b : ℝ) :
    Integrable (fun x => S.room_error b (chunk n x)) p.μ := by
  have e : (fun x => S.room_error b (chunk n x)) =
      (fun x => max (b - Drift.total (shift 1) S.loss n x) 0) := by
    funext x
    rw [←word_loss,sub_neg_eq_add,Similarities.room_error]
  rw [e]
  exact ((integrable_const b).sub (d.total_loss n)).sup (integrable_const (0:ℝ))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Deviations in the natural logarithmic scale have sublinear
mean, with no moment beyond the first. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

def deviation (S : Similarities A E) (p : Law A) (n : ℕ) (w : List A) :=
  |n * Trip.chi p S.ρ + Real.log (Trip.factor S.ρ w)|

def time (S : Similarities A E) (p : Law A) (b : ℝ) := ⌊b * (Trip.chi p S.ρ)⁻¹⌋₊

end Similarities

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] {S : Similarities A E} [Countable A] [MeasurableSingletonClass A]
    (d : IntegrableWords p S)

omit [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A] in
theorem deviation_eq (S : Similarities A E) (p : Law A) (n : ℕ) (x : Path A) :
    S.deviation p n (chunk n x) =
      |Drift.total (shift 1) S.loss n x - n * Trip.chi p S.ρ| := by
  rw [Similarities.deviation,←word_loss,abs_sub_comm,sub_neg_eq_add]

include d
omit [FiniteDimensional ℝ E] in
theorem deviation_integrable (n : ℕ) :
    Integrable (fun x => S.deviation p n (chunk n x)) p.μ := by
  simp only [deviation_eq]
  exact ((d.total_loss n).sub (integrable_const _)).abs

omit [FiniteDimensional ℝ E] in
theorem deviation_limit :
    Tendsto (fun n : ℕ => (∫ x, S.deviation p n (chunk n x) ∂p.μ) / n)
      atTop (𝓝 0) := by
  have l := Average.mean p.erg S.loss_m d.clock (fun x => (S.loss_pos x).le)
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards with x
  change |Average.avg (shift 1) S.loss n x - Trip.chi p S.ρ| = _
  rw [deviation_eq,show ∀ x : ℝ, |x| / (n:ℝ) = |x / n| by
    intro x; rw [abs_div,Nat.abs_cast],
    sub_div,mul_div_cancel_left₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne']
  rfl

omit [FiniteDimensional ℝ E] in
theorem time_large : Tendsto (S.time p) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_mul_const (inv_pos.mpr d.positive_chi))

omit [FiniteDimensional ℝ E] in
theorem time_rate :
    Tendsto (fun b => (S.time p b : ℝ) / b) atTop (𝓝 (Trip.chi p S.ρ)⁻¹) := by
  have a := inv_pos.mpr d.positive_chi
  have l := (tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_mul_const a)).mul_const
    (Trip.chi p S.ρ)⁻¹
  rw [one_mul] at l
  apply l.congr'
  filter_upwards with b
  change (S.time p b:ℝ) / (b * (Trip.chi p S.ρ)⁻¹) * (Trip.chi p S.ρ)⁻¹ = _
  rw [←div_div,div_mul_cancel₀ _ a.ne']

omit [FiniteDimensional ℝ E] in
theorem reparameterize {f : ℕ → ℝ} {c : ℝ}
    (l : Tendsto (fun n => f n / n) atTop (𝓝 c)) :
    Tendsto (fun b => f (S.time p b) / b) atTop (𝓝 (c * (Trip.chi p S.ρ)⁻¹)) := by
  apply ((l.comp d.time_large).mul d.time_rate).congr'
  filter_upwards [d.time_large.eventually (eventually_gt_atTop 0)] with b hb
  change f (S.time p b) / _ * _ = _
  rw [←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hb).ne']

end IntegrableWords

end CutOverlaps.History.Junction
end
