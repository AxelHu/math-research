import CutOverlaps.JunctionLocalization
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.CondDistrib

/-! Along the first n iterates the j-th error uses the remaining
length n-j. Integrability alone controls the last fixed number of terms
by a difference of two ergodic averages. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

open Drift
namespace Average
variable {T : Ω → Ω} {f : Ω → ℝ} [IsProbabilityMeasure μ]

variable {g : ℕ → Ω → ℝ}

def triangle (T : Ω → Ω) (g : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :=
  (∑ i ∈ Finset.range n, g (n-i) (T^[i] x)) / n

omit [MeasurableSpace Ω] in
theorem estimate {x : Ω} (h : ∀ i n : ℕ, |g n (T^[i] x)| ≤ f (T^[i] x)) (n k : ℕ) :
    |triangle T g (n+k) x| ≤ total T (envelope g k) n x / (n+k:ℕ) +
      avg T f (n+k) x - total T f n x / (n+k:ℕ) := by
  rw [triangle,abs_div,Nat.abs_cast,avg,←add_div,←sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold total
  rw [Finset.sum_range_add,Finset.sum_range_add (fun i => f (T^[i] x)),add_sub_assoc,
    add_sub_cancel_left]
  refine add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)
  · intro i hi
    exact envelope_ge (h i) (by have := Finset.mem_range.mp hi; omega)
  intro i _
  exact h _ _

omit [MeasurableSpace Ω] in
theorem denominator {x : Ω} {a : ℝ}
    (l : Tendsto (fun n => avg T f n x) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n => total T f n x / (n+k:ℕ)) atTop (𝓝 a) := by
  have h := l.mul (tendsto_natCast_div_add_atTop (k:ℝ))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [avg,←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne',
    Nat.cast_add]

theorem diagonal (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) (m : ∀ n, Measurable (g n))
    (b : ∀ᵐ x ∂μ, ∀ n, |g n x| ≤ f x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => triangle T g n x) atTop (𝓝 0) := by
  have all := ae_all_iff.mpr fun k => point erg (envelope_m m k)
    (envelope_int m it b k) (envelope_nn g k)
  have good := ae_all_iff.mpr fun i => (erg.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae b
  filter_upwards [all,good,point erg mf it nn] with x hx dx p
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (abs_nonneg _),?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ((upper_small m it b l).eventually_lt_const ha).exists
  have e := ((denominator (hx k) k).add ((tendsto_add_atTop_iff_nat k).mpr p)).sub
    (denominator p k)
  rw [add_sub_cancel_right] at e
  obtain ⟨N,hN⟩ := eventually_atTop.mp (e.eventually_lt_const hk)
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have eq : n = n-k+k := by omega
  rw [eq]
  exact (estimate dx (n-k) k).trans_lt (hN _ (by omega))

end Average

end CutOverlaps.History.Junction
end

/-! Under domination of joint measures the domination holds also
on almost every posterior, with respect to the smaller marginal. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {Ω X Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : I → Measure X} {D : ℝ}

open ProbabilityTheory Phase
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem joint_mass (κ : Kernel Z X) [IsSFiniteKernel κ] (r : ℝ) :
    Measurable (fun z : Z × X => (κ z.1).real (ball z.2 r)) := by
  have e : MeasurableSet {z : (Z × X) × X | dist z.2 z.1.2 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  exact (Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap Prod.fst measurable_fst) e).ennreal_toReal

theorem joint_dyadic (κ : Kernel Z X) [IsSFiniteKernel κ] (D : ℝ) :
    MeasurableSet {z : Z × X | Ball.Dyadic (κ z.1) D z.2} := by
  change MeasurableSet ({z : Z × X | ∀ n, 0 < (κ z.1).real (ball z.2 (period n))} ∩
    {z | Tendsto (fun n : ℕ => bits ((κ z.1).real (ball z.2 (period n))) / n) atTop (𝓝 D)})
  apply MeasurableSet.inter
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (joint_mass κ _)
  apply measurableSet_tendsto (𝓝 D)
  intro n
  exact (((joint_mass κ (period n)).log.neg).div_const _).div_const _

variable [HasBesicovitchCovering X] [StandardBorelSpace X] [Nonempty X]
    {ξ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ξ] {g : X → Z}

def Fibre (μ : Measure X) [IsFiniteMeasure μ] (g : X → Z) (D : ℝ) :=
  ∀ᵐ z ∂μ.map g, Ball.Exact (condDistrib id g μ z) D

theorem on_joint (m : Measurable g) (ac : ξ ≪ μ) (h : Fibre ξ g D) :
    ∀ᵐ z ∂ξ.map (fun x => (g x,id x)), Ball.Dyadic (condDistrib id g μ z.1) D z.2 := by
  have rel : ξ.map g ⊗ₘ condDistrib id g ξ ≪ μ.map g ⊗ₘ condDistrib id g μ := by
    rw [compProd_map_condDistrib measurable_id.aemeasurable,
      compProd_map_condDistrib measurable_id.aemeasurable]
    exact ac.map (m.prodMk measurable_id)
  rw [←compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.ae_compProd_iff (joint_dyadic _ _)]
  filter_upwards [rel.kernel_of_compProd,h] with z az hz using dyadic_transfer az hz

end Density

end CutOverlaps.History.Junction
end

/-! Revealing a countable endpoint costs a negligible amount whenever
its law is uniformly tight and the reported alphabet grows at most
exponentially. We never take the entropy of the endpoint. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

variable [Countable J] [IsProbabilityMeasure μ]

def outside (Y : Report Ω J) (T : Finset J) := {x | Y x ∉ T}

theorem outside_m (Y : Report Ω J) (T : Finset J) : MeasurableSet (Y.outside T) :=
  Y.observe (fun j => j ∉ T)

theorem endpoint_allowance (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Report Ω J)
    (T : Finset J) :
    ∃ f : Ω → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ T.card / Real.log 2 ∧
      ∀ᵐ x ∂μ, 0 ≤ f x ∧ (Y x ∈ T → info μ Y x ≤ f x) := by
  let q := fun j => if j ∈ T then (1:ℝ) else 0
  have nq (j) : 0 ≤ q j := by unfold q; split <;> norm_num
  have ht : HasSum q (T.card:ℝ) := by
    convert hasSum_sum_of_ne_finset_zero
      (s := T) (f := q) (fun j hj => if_neg hj) using 1
    · simp [q]
    · infer_instance
  obtain ⟨it,le⟩ := ratio_estimate μ Y nq ht.summable _ ht.tsum_eq.le
  refine ⟨fun x => ratio μ Y q x / Real.log 2,it.div_const _,?_,?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right le log_two_pos.le
  filter_upwards [live μ Y] with x hx
  refine ⟨div_nonneg (div_nonneg (nq _) hx.le) log_two_pos.le,fun ht => ?_⟩
  have h := compare hx (show 0 < q (Y x) from by simp [q,ht])
  rw [show bits (q (Y x)) = 0 by simp [bits,q,ht],zero_add] at h
  exact h.trans (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) log_two_pos.le)

variable [Fintype I] [Nonempty I]

theorem letter_allowance (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    ∃ f : Ω → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 / Real.log 2 ∧
      ∀ᵐ x ∂μ, 0 ≤ f x ∧ info μ X x ≤ Real.log (Fintype.card I) / Real.log 2 + f x := by
  let b := (Fintype.card I:ℝ)
  let q := fun _ : I => b⁻¹
  have bp : 0 < b := by unfold b; positivity
  have ht : HasSum q 1 := by
    convert hasSum_fintype q using 1
    simp only [q,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_inv_cancel₀ bp.ne').symm
  have pos (i : I) : 0 < q i := inv_pos.mpr bp
  obtain ⟨it,le⟩ := ratio_estimate μ X (fun i => (pos i).le) ht.summable 1 ht.tsum_eq.le
  refine ⟨fun x => ratio μ X q x / Real.log 2,it.div_const _,?_,?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right le log_two_pos.le
  filter_upwards [live μ X] with x hx
  refine ⟨div_nonneg (div_nonneg (pos (X x)).le hx.le) log_two_pos.le,?_⟩
  have h := compare hx (pos (X x))
  rw [show bits (q (X x)) = Real.log b / Real.log 2 by simp [bits,q]] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ zero_le_one) log_two_pos.le))

theorem endpoint_price (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    (Y : Report Ω J) (T : Finset J) :
    H μ X ≤ given μ X Y + (T.card + 1 : ℝ)/Real.log 2 +
      μ.real (Y.outside T) * (Real.log (Fintype.card I) / Real.log 2) := by
  let b := Real.log (Fintype.card I) / Real.log 2
  let E := Y.outside T
  have mE := Y.outside_m T
  obtain ⟨f,if',cf,hf⟩ := endpoint_allowance μ Y T
  obtain ⟨g,ig,cg,hg⟩ := letter_allowance μ X
  have ix := (uniform μ X).1
  have ic := (conditional_cost Y ix).1
  have ie : Integrable (E.indicator (fun _ => b)) μ := (integrable_const b).indicator mE
  have le : ∀ᵐ x ∂μ, info μ X x ≤ conditionalInfo μ X Y x + (f x + g x) +
      E.indicator (fun _ => b) x := by
    filter_upwards [hf,hg,live μ (X.pair Y),conditional_nn μ X Y] with x h k l c
    by_cases hx : Y x ∈ T
    · have sub : info μ X x ≤ info μ (X.pair Y) x :=
        bits_le l (measureReal_mono fun _ hy => congrArg Prod.fst hy)
      rw [Set.indicator_of_notMem (show x ∉ E from not_not.mpr hx),add_zero,conditionalInfo]
      linarith only [h.2 hx,k.1,sub]
    rw [Set.indicator_of_mem (show x ∈ E from hx)]
    exact k.2.trans (by unfold b; linarith only [c,h.1])
  have z := integral_mono_ae ix ((ic.add (if'.add ig)).add ie) le
  rw [integral_add' (ic.add (if'.add ig)) ie,integral_add' ic (if'.add ig),
    integral_add' if' ig,integral_indicator (show MeasurableSet E from mE),
    setIntegral_const,smul_eq_mul] at z
  rw [add_div]
  exact z.trans (add_le_add (add_le_add le_rfl (add_le_add cf cg)) le_rfl)

end Report

end CutOverlaps.History.Junction
end

/-! The mass of a conditional ball and its submass from the
realized symbol, on the original sample space. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {F : Ω → Z} (m : Measurable F)

def whole (F : Ω → Z) (x : Ω) (r : ℝ) := K.row x {y | dist (F y) (F x) ≤ r}

def part (F : Ω → Z) (x : Ω) (r : ℝ) :=
  K.row x ({y | dist (F y) (F x) ≤ r} ∩ R.fibre (R x))

def fraction (F : Ω → Z) (x : Ω) (r : ℝ) := K.part R F x r / K.whole F x r

def localInfo (F : Ω → Z) (x : Ω) (r : ℝ) := bits (K.fraction R F x r).toReal

include m
variable (r : ℝ)

theorem whole_m : Measurable (fun x => K.whole F x r) :=
  Kernel.measurable_kernel_prodMk_left (κ := K.row) (measurableSet_le
    ((m.comp measurable_snd).dist (m.comp measurable_fst)) measurable_const)

theorem part_m : Measurable (fun x => K.part R F x r) :=
  select_m R (fun i => Kernel.measurable_kernel_prodMk_left (κ := K.row)
    ((measurableSet_le ((m.comp measurable_snd).dist (m.comp measurable_fst))
      measurable_const).inter (measurable_snd (R.fibre_m i))))

theorem fraction_m : Measurable (fun x => K.fraction R F x r) :=
  (K.part_m R m r).div (K.whole_m m r)

theorem localInfo_m : Measurable (fun x => K.localInfo R F x r) :=
  ((K.fraction_m R m r).ennreal_toReal.log.neg).div_const _

omit [SecondCountableTopology Z] in
theorem whole_eq (x : Ω) :
    K.whole F x r = ((K.row x).map F) (Metric.closedBall (F x) r) :=
  (Measure.map_apply m Metric.isClosed_closedBall.measurableSet).symm

omit [Countable I] [SecondCountableTopology Z] in
theorem part_eq (x : Ω) :
    K.part R F x r =
    (((K.row x).restrict (R.fibre (R x))).map F) (Metric.closedBall (F x) r) := by
  rw [Measure.map_apply m Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply (m Metric.isClosed_closedBall.measurableSet)]
  rfl

theorem live (hr : 0 < r) : ∀ᵐ x ∂μ, 0 < K.part R F x r := by
  apply K.recover (measurableSet_lt measurable_const (K.part_m R m r))
  filter_upwards [K.fibre] with x good
  have su (i : I) : ∀ᵐ y ∂K.row x, R y = i →
      F y ∈ (((K.row x).restrict (R.fibre i)).map F).support :=
    (ae_restrict_iff' (R.fibre_m i)).mp (ae_of_ae_map m.aemeasurable Measure.support_mem_ae)
  filter_upwards [good,ae_all_iff.mpr su] with y hy sy
  rw [K.part_eq R m r y,K.fixed hy]
  exact (Measure.mem_support_iff_forall _).mp (sy (R y) rfl) _
    (Metric.closedBall_mem_nhds _ hr)

omit m [BorelSpace Z] [SecondCountableTopology Z] [Countable I] [MeasurableSpace Z] in
theorem contained (F : Ω → Z) (x : Ω) : K.part R F x r ≤ K.whole F x r :=
  measure_mono inter_subset_left

omit m [BorelSpace Z] [SecondCountableTopology Z] [Countable I] [MeasurableSpace Z] in
theorem localInfo_nn (F : Ω → Z) (x : Ω) : 0 ≤ K.localInfo R F x r := by
  have real : (K.fraction R F x r).toReal ≤ 1 := by
    rw [fraction,ENNReal.toReal_div]
    rcases (ENNReal.toReal_nonneg (a := K.whole F x r)).eq_or_lt with e|h
    · rw [←e,div_zero]; exact zero_le_one
    exact (div_le_one h).mpr (ENNReal.toReal_mono (measure_ne_top _ _) (K.contained R r F x))
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg real))
    log_two_pos.le

end Conditional

end CutOverlaps.History.Junction
end

/-! Exact dimensionality is inherited from equal-dimensional
components, even on the fibres of any measurable observation. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {Ω X Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : I → Measure X} {D : ℝ}

open ProbabilityTheory
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [HasBesicovitchCovering X] [IsProbabilityMeasure μ] [∀ i, IsFiniteMeasure (ν i)]

theorem Cover.law (c : Cover μ ν) (h : ∀ i, Ball.Exact (ν i) D) :
    Ball.Hausdorff μ D :=
  complete μ (c.together _ (Ball.measurable_dyadic μ D)
    (fun i => dyadic_transfer (c.dominated i) (h i)))

variable [StandardBorelSpace X] [Nonempty X] {g : X → Z}

theorem Cover.fibres (c : Cover μ ν) (m : Measurable g) (h : ∀ i, Fibre (ν i) g D) :
    ∀ᵐ z ∂μ.map g, Ball.Hausdorff (condDistrib id g μ z) D := by
  have j := (c.map (m.prodMk measurable_id)).together _
    (joint_dyadic (condDistrib id g μ) D) (fun i => on_joint m (c.dominated i) (h i))
  have l : ∀ᵐ z ∂μ.map g ⊗ₘ condDistrib id g μ,
      Ball.Dyadic (condDistrib id g μ z.1) D z.2 := by
    rwa [compProd_map_condDistrib measurable_id.aemeasurable]
  filter_upwards [Measure.ae_ae_of_ae_compProd l] with z hz using complete _ hz

variable {p : Law Ω} {Y : MobiusOverlaps.Cuts.Path Ω → X}

instance conditional_finite (p : Law Ω) (s : ℕ) : IsFiniteMeasure (p.atState s) := by
  by_cases hs : s ∈ p.active
  · haveI := p.at_prob hs
    infer_instance
  have e : p.μ (p.cell s) = 0 := not_not.mp hs
  rw [Law.atState,ProbabilityTheory.cond_eq_zero.mpr (Or.inr e)]
  infer_instance

omit [StandardBorelSpace X] [Nonempty X] in
theorem mixture (m : Measurable Y)
    (h : ∀ s ∈ p.active, Ball.Exact ((p.atState s).map Y) D) :
    Ball.Hausdorff (p.μ.map Y) D := by
  haveI : IsProbabilityMeasure (p.μ.map Y) := Measure.isProbabilityMeasure_map m.aemeasurable
  exact ((states p).map m).law fun i => h _ i.property

theorem mixture_fibres (m : Measurable Y) (mg : Measurable g)
    (h : ∀ s ∈ p.active, Fibre ((p.atState s).map Y) g D) :
    ∀ᵐ z ∂(p.μ.map Y).map g, Ball.Hausdorff (condDistrib id g (p.μ.map Y) z) D := by
  haveI : IsProbabilityMeasure (p.μ.map Y) := Measure.isProbabilityMeasure_map m.aemeasurable
  exact ((states p).map m).fibres mg (fun i => h _ i.property)

end Density

end CutOverlaps.History.Junction
end

/-! Entropy comparisons for countable reports. If the decoder is
given the endpoints, these labels do not enter the price. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

variable [Countable I] [Countable J] [Countable K] [IsProbabilityMeasure μ]

theorem conditional_finer (cx : FiniteCost μ X) (cy : FiniteCost μ Y)
    (e : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Z y = Z x → X y = X x → Y y = Y x) :
    given μ Y Z ≤ H μ X := by
  have le : ∀ᵐ x ∂μ, conditionalInfo μ Y Z x ≤ conditionalInfo μ X Z x := by
    filter_upwards [e,live μ (X.pair Z)] with x h l
    refine sub_le_sub ?_ le_rfl
    refine bits_le l (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [h] with y a
    intro b
    have e : Z y = Z x := congrArg Prod.snd b
    exact Prod.ext (a e (congrArg Prod.fst b)) e
  obtain ⟨ix,u⟩ := conditional_cost Z cx
  exact (integral_mono_ae (conditional_cost Z cy).1 ix le).trans u

omit [Countable I] [IsProbabilityMeasure μ] in
theorem info_pull {ν : Measure Δ} {u : Δ → Ω} (h : MeasurePreserving u ν μ)
    (X : Report Ω I) (x : Δ) :
    info ν (X.pull h.measurable) x = info μ X (u x) := by
  have e := h.measure_preimage (X.fibre_m (X (u x))).nullMeasurableSet
  exact congrArg (fun a : ENNReal => bits a.toReal) e

omit [IsProbabilityMeasure μ] in
theorem h_pull {ν : Measure Δ} {u : Δ → Ω} (h : MeasurePreserving u ν μ) (X : Report Ω I) :
    H ν (X.pull h.measurable) = H μ X := by
  simp only [H,info_pull h]
  have eq := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable (info μ X) (ν.map u) from (info_m μ X).aestronglyMeasurable)
  rwa [h.map_eq,eq_comm] at eq

omit [Countable I] [IsProbabilityMeasure μ] in
theorem cost_pull {ν : Measure Δ} {u : Δ → Ω} (h : MeasurePreserving u ν μ) (c : FiniteCost μ X) :
    FiniteCost ν (X.pull h.measurable) := by
  simp only [FiniteCost,show info ν (X.pull h.measurable) = info μ X ∘ u
    from funext (info_pull h X)]
  exact h.integrable_comp_of_integrable c

theorem price_event {B : Set Ω} (m : MeasurableSet B) (liveB : μ B ≠ 0) (c : FiniteCost μ X) :
    FiniteCost (ProbabilityTheory.cond μ B) X ∧
      H (ProbabilityTheory.cond μ B) X ≤ ∫ x, info μ X x ∂ProbabilityTheory.cond μ B := by
  let ν := ProbabilityTheory.cond μ B
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure liveB
  have it : Integrable (info μ X) ν := (show Integrable (info μ X) μ from c).restrict.smul_measure
    (ENNReal.inv_ne_top.mpr liveB)
  have h : ∀ᵐ x ∂ν, 0 < mass μ X (X x) := by
    unfold ν ProbabilityTheory.cond
    rw [Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)),ae_restrict_iff' m]
    exact (live μ X).mono fun _ hp _ => hp
  exact predict (X := X) (nn μ X) (total μ X) it (h.mono fun _ hx => ⟨hx,rfl⟩)

end Report

end CutOverlaps.History.Junction
end

/-! Uniformly over a countable family of positive bounded radii,
the conditional information above the letter price has an exponential
tail. The letter alphabet itself may be countably infinite. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {F : Ω → Z} (m : Measurable F)

variable {J : Type*} [Countable J] {r : J → ℝ} {B : ℝ}

def rare (F : Ω → Z) (r : J → ℝ) (t : ℝ≥0∞) :=
  {x | ∃ i, K.part R F x (r i) ≤ t * K.probability R x * K.whole F x (r i)}

include m in
theorem rare_m (r : J → ℝ) (t : ℝ≥0∞) : MeasurableSet (K.rare R F r t) := by
  unfold rare
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le (K.part_m R m _)
    ((measurable_const.mul (K.probability_m R)).mul (K.whole_m m _))

def low (ξ ν : Measure Z) (r : J → ℝ) (c : ℝ≥0∞) :=
  {z | ∃ i, ν (Metric.closedBall z (r i)) ≤ c * ξ (Metric.closedBall z (r i))}

theorem low_m (ξ ν : Measure Z) [SFinite ξ] [SFinite ν] (r : J → ℝ) (c : ℝ≥0∞) :
    MeasurableSet (low ξ ν r c) := by
  have m (ξ : Measure Z) [SFinite ξ] (u : ℝ) :
      Measurable (fun z => ξ (Metric.closedBall z u)) :=
    measurable_measure_prodMk_left (ν := ξ)
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  unfold low
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_le (m ν _) (measurable_const.mul (m ξ _))

variable [HasBesicovitchCovering Z] [IsProbabilityMeasure μ]

include m in
theorem tail_bound (pos : ∀ i, 0 < r i) (le : ∀ i, r i ≤ B) :
    ∃ N : ℕ, ∀ t : ℝ≥0∞, μ (K.rare R F r t) ≤ N * t := by
  obtain ⟨N,d⟩ := maximal Z
  refine ⟨N,fun t => ?_⟩
  rw [K.total_event (K.rare_m R m r t)]
  apply lintegral_le_const
  filter_upwards [K.fibre] with x hx
  let P := K.row x
  let Q := P.map F
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map m.aemeasurable
  have one (a : I) : P (K.rare R F r t ∩ R.fibre a) ≤ N * t * P (R.fibre a) := by
    let ν := (P.restrict (R.fibre a)).map F
    let L := low Q ν r (t * P (R.fibre a))
    have h : ν L ≤ N * (t * P (R.fibre a)) := by
      apply d Q ν L B
      rintro z ⟨i,b⟩
      exact ⟨r i,pos i,le i,b⟩
    rw [mul_assoc]
    apply le_trans _ h
    have mL : MeasurableSet L := low_m _ _ _ _
    rw [show ν = (P.restrict (R.fibre a)).map F from rfl,Measure.map_apply m mL,
      Measure.restrict_apply (m mL)]
    apply measure_mono_ae
    filter_upwards [hx] with y hy
    rintro ⟨⟨i,b⟩,e⟩
    refine ⟨⟨i,?_⟩,e⟩
    change R y = a at e
    rwa [K.part_eq R m,probability,K.whole_eq m,K.fixed hy,e] at b
  have e : K.rare R F r t = ⋃ a, K.rare R F r t ∩ R.fibre a := by
    rw [←inter_iUnion,R.cover,inter_univ]
  rw [e]
  apply (measure_iUnion_le _).trans
  refine (ENNReal.tsum_le_tsum one).trans_eq ?_
  rw [ENNReal.tsum_mul_left,←measure_iUnion R.separate R.fibre_m,R.cover,measure_univ,mul_one]

end Conditional

end CutOverlaps.History.Junction
end

/-! The information of a fixed event need only be paid once. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

variable [Countable I] [IsProbabilityMeasure μ] {B : Set Ω}

theorem adjust (m : MeasurableSet B) (liveB : μ B ≠ 0) (c : FiniteCost μ X) :
    let ν := ProbabilityTheory.cond μ B
    (∫ x in B, info μ X x ∂μ) ≤ μ.real B * (H ν X + bits (μ.real B)) := by
  let ν := ProbabilityTheory.cond μ B
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure liveB
  have pB : 0 < μ.real B := ENNReal.toReal_pos liveB (measure_ne_top _ _)
  have it : Integrable (info μ X) ν := (show Integrable (info μ X) μ from c).restrict.smul_measure
    (ENNReal.inv_ne_top.mpr liveB)
  have iv := (price_event m liveB c).1
  have e : ∀ᵐ x ∂ν, info μ X x ≤ info ν X x + bits (μ.real B) := by
    filter_upwards [live ν X] with x hx
    change bits _ ≤ bits (mass ν X (X x)) + _
    rw [←bits_mul hx pB]
    apply bits_le (mul_pos hx pB)
    unfold mass Measure.real ν
    rw [←ENNReal.toReal_mul,ProbabilityTheory.cond_mul_eq_inter m]
    exact measureReal_mono inter_subset_right
  have le := integral_mono_ae it (Integrable.add iv (integrable_const _)) e
  rw [integral_add' iv (integrable_const _),integral_const,probReal_univ,one_smul] at le
  change (∫ x, info μ X x ∂(μ B)⁻¹ • μ.restrict B) ≤ _ at le
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at le
  exact (inv_mul_le_iff₀ pB).mp le

theorem adjust_all (m : MeasurableSet B) (c : FiniteCost μ X) :
    let ν := ProbabilityTheory.cond μ B
    (∫ x in B, info μ X x ∂μ) ≤ μ.real B * (H ν X + bits (μ.real B)) := by
  by_cases l : μ B = 0
  · simp [Measure.restrict_eq_zero.mpr l,Measure.real_def,l]
  exact adjust m l c

end Report

end CutOverlaps.History.Junction
end

/-! Sum the exceptional probabilities without any entropy bound
on the conditioning observations. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {F : Ω → Z} (m : Measurable F)

variable {J : Type*} [Countable J] {r : J → ℝ} {B : ℝ}

open Components

def dyad (n : ℕ) := ((2:ℝ≥0∞)⁻¹)^n

theorem dyad_real (n : ℕ) : (dyad n).toReal = tolerance n := by
  simp [dyad,ENNReal.toReal_pow,ENNReal.toReal_inv,tolerance_nat,one_div]

omit [Countable J] [MeasurableSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    [Countable I] in
theorem excess {x : Ω} (hp : 0 < (K.probability R x).toReal)
    (i : J) (hw : 0 < K.whole F x (r i)) (k : ℕ)
    (h : K.surprise R x + k < K.localInfo R F x (r i)) : x ∈ K.rare R F r (dyad k) := by
  have wp : K.whole F x (r i) ≠ ∞ := measure_ne_top _ _
  have pt : K.probability R x ≠ ∞ := measure_ne_top _ _
  have d : dyad k ≠ ∞ := by unfold dyad; finiteness
  refine ⟨i,(ENNReal.div_le_iff hw.ne' wp).mp ?_⟩
  apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (measure_ne_top _ _) hw.ne')
    (ENNReal.mul_ne_top d pt)).mp
  rw [ENNReal.toReal_mul,dyad_real]
  by_contra! no
  have le := Report.bits_le (mul_pos (tolerance_pos k) hp) no.le
  rw [Report.bits_mul (tolerance_pos _) hp,Angles.bits_tolerance,add_comm] at le
  exact h.not_ge le

def excessCount (F : Ω → Z) (r : J → ℝ) (x : Ω) :=
  ∑' k : ℕ, (K.rare R F r (dyad k)).indicator (fun _ => (1:ℝ≥0∞)) x

include m in
theorem count_m (r : J → ℝ) : Measurable (K.excessCount R F r) :=
  Measurable.ennreal_tsum fun _ => measurable_const.indicator (K.rare_m R m r _)

variable [HasBesicovitchCovering Z] [IsProbabilityMeasure μ]

include m in
theorem count_finite (pos : ∀ i, 0 < r i) (le : ∀ i, r i ≤ B) :
    (∫⁻ x, K.excessCount R F r x ∂μ) ≠ ∞ := by
  obtain ⟨N,h⟩ := K.tail_bound R m pos le
  have e := fun k => K.rare_m R m r (dyad k)
  unfold excessCount
  rw [lintegral_tsum (fun i => (measurable_const.indicator (e i)).aemeasurable)]
  simp only [lintegral_indicator (e _),setLIntegral_const,one_mul]
  apply ne_of_lt
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k => h (dyad k)))
  rw [ENNReal.tsum_mul_left,show (∑' k, dyad k) = 2 from ENNReal.tsum_geometric_two]
  finiteness

end Conditional

end CutOverlaps.History.Junction
end

/-! One integrable envelope controls all conditional symbol costs in
a countable family of balls, e.g. all possible word radii. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {F : Ω → Z} (m : Measurable F)

variable {J : Type*} [Countable J] {r : J → ℝ} {B : ℝ}

variable [HasBesicovitchCovering Z] [IsProbabilityMeasure μ]

include m in
theorem envelope (pos : ∀ i, 0 < r i) (le : ∀ i, r i ≤ B) (c : Report.FiniteCost μ R) :
    ∃ u : Ω → ℝ, Measurable u ∧ Integrable u μ ∧ (∀ x, 0 ≤ u x) ∧
      ∀ᵐ x ∂μ, ∀ i, K.localInfo R F x (r i) ≤ u x := by
  let w := K.excessCount R F r
  have mw : Measurable w := K.count_m R m r
  have fi : (∫⁻ x, w x ∂μ) ≠ ∞ := K.count_finite R m pos le
  have uw := integrable_toReal_of_lintegral_ne_top mw.aemeasurable fi
  refine ⟨fun x => K.surprise R x + (w x).toReal,(K.surprise_m R).add mw.ennreal_toReal,
    (K.cost R c).1.add uw,fun x => add_nonneg (K.surprise_nn R x)
      ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_lt_top mw fi,K.positive R,ae_all_iff.mpr fun i => K.live R m _ (pos i)]
    with x fin hp good
  intro i
  by_contra! too
  let n := ⌊(w x).toReal⌋₊
  have sum : (n+1:ℕ) ≤ w x := by
    have e (k : ℕ) (hk : k ∈ Finset.range (n+1)) : x ∈ K.rare R F r (dyad k) := by
      have kl : (k:ℝ) ≤ (w x).toReal := le_trans (Nat.cast_le.mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (Nat.floor_le ENNReal.toReal_nonneg)
      exact K.excess R hp i ((good i).trans_le (K.contained R _ _ _)) k
        ((add_le_add le_rfl kl).trans_lt too)
    have a := ENNReal.sum_le_tsum (f := fun k : ℕ =>
      (K.rare R F r (dyad k)).indicator (fun _ => (1:ℝ≥0∞)) x) (Finset.range (n+1))
    have b := Finset.sum_congr (rfl : Finset.range (n+1) = _) (fun k hk =>
      Set.indicator_of_mem (e k hk) (fun _ => (1:ℝ≥0∞)))
    rw [b,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at a
    exact a
  have a := ENNReal.toReal_mono fin.ne sum
  rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one] at a
  exact (Nat.lt_floor_add_one (w x).toReal).not_ge a

end Conditional

end CutOverlaps.History.Junction
end
