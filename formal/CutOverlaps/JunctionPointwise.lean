import CutOverlaps.DyadicSet
import CutOverlaps.EventDrift
import CutOverlaps.Gibbs
import CutOverlaps.PairSliceKernel
import CutOverlaps.PointDrift
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ConditionalProbability

/-! A regular conditional law indexed by the original sample. The
conditional law can be pulled back through a measure-preserving
bijection, without inverting possibly overlapping observations. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

structure Conditional (μ : Measure Ω) (U : Ω → X) where
  row : Kernel Ω Ω
  [prob : IsMarkovKernel row]
  fixed : ∀ {x y}, U x = U y → row x = row y
  fibre : ∀ᵐ x ∂μ, ∀ᵐ y ∂row x, U y = U x
  total : ∀ {f : Ω → ℝ≥0∞}, Measurable f →
    (∫⁻ x, ∫⁻ y, f y ∂row x ∂μ) = ∫⁻ y, f y ∂μ

attribute [instance] Conditional.prob

namespace Conditional

variable [IsProbabilityMeasure μ] [Nonempty Ω] [StandardBorelSpace Ω] [MeasurableEq X]

def given (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → X} (m : Measurable U) :
    Conditional μ U where
  row := (Slice.posterior μ U).comap U m
  fixed := by
    intro x y h
    rw [Kernel.comap_apply,Kernel.comap_apply,h]
  fibre := by
    exact ae_of_ae_map m.aemeasurable (Slice.realized (μ := μ) m)
  total := by
    intro f mf
    have t : (∫⁻ x, ∫⁻ y, f y ∂Slice.posterior μ U (U x) ∂μ) =
        ∫⁻ u, ∫⁻ y, f y ∂Slice.posterior μ U u ∂μ.map U :=
      (lintegral_map mf.lintegral_kernel m).symm
    have e : (Slice.posterior μ U) ∘ₘ μ.map U = μ := by
      rw [Slice.posterior,condDistrib_comp_map m.aemeasurable measurable_id.aemeasurable,
        Measure.map_id]
    refine t.trans ?_
    rw [←Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable]
    exact congrArg (fun ν => ∫⁻ y, f y ∂ν) e

end Conditional

end CutOverlaps.History.Junction
end

/-! Ergodic averages of nonnegative integrable observables. Truncate
only in the lower estimate. No moment beyond the first is used. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

open Drift
namespace Average
variable {T : Ω → Ω} {f : Ω → ℝ} [IsProbabilityMeasure μ]

def avg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) := total T f n x / n

omit [IsProbabilityMeasure μ] in
theorem average_integral (h : MeasurePreserving T μ μ) (mf : Measurable f)
    (it : Integrable f μ) (n : ℕ) (hn : 0 < n) :
    (∫ x, avg T f n x ∂μ) = ∫ x, f x ∂μ := by
  have e (i : ℕ) : (∫ x, f (T^[i] x) ∂μ) = ∫ x, f x ∂μ := by
    have hi := h.iterate i
    have a := integral_map hi.measurable.aemeasurable
      (show AEStronglyMeasurable f (μ.map T^[i]) from mf.aestronglyMeasurable)
    rwa [hi.map_eq,eq_comm] at a
  have pos : (n:ℝ) ≠ 0 := by positivity
  unfold avg total
  rw [integral_div,integral_finset_sum (f := fun i x => f (T^[i] x)) _ (fun i _ =>
    (h.iterate i).integrable_comp_of_integrable it)]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel_left₀ _ pos]

theorem lower (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : a < ∫ x, f x ∂μ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, a ≤ avg T f n x := by
  let g := fun (k : ℕ) (x : Ω) => min (k:ℝ) (f x)
  have mg (k : ℕ) : Measurable (g k) := measurable_const.min mf
  have ig (k : ℕ) : Integrable (g k) μ :=
    it.mono_nonneg (mg k).aestronglyMeasurable
      (Eventually.of_forall (fun x => le_min (Nat.cast_nonneg k) (nn x)))
      (Eventually.of_forall fun _ => min_le_right _ _)
  have lim : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence f
      (fun k => (mg k).aestronglyMeasurable) it
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g k x from
        le_min (Nat.cast_nonneg k) (nn x))]
      exact min_le_right _ _
    refine Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq ?_
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (f x))).mono
      fun _ h => min_eq_right h
  obtain ⟨k,hk⟩ := (lim.eventually_const_lt ha).exists
  filter_upwards [point_lower erg (mg k) (ig k) (fun x => min_le_left _ _) hk] with x hx
  filter_upwards [hx,eventually_gt_atTop 0] with n hn pos
  apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
  rw [mul_comm]
  exact hn.trans (Finset.sum_le_sum (fun _ _ => min_le_right _ _))

theorem lower_all (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, Tendsto (fun n => max ((∫ z, f z ∂μ) - avg T f n x) 0) atTop (𝓝 0) := by
  let m := ∫ z, f z ∂μ
  have good := ae_all_iff.mpr fun k : ℕ => lower erg mf it nn
    (show m - 1/((k:ℝ)+1) < m from sub_lt_self _ (by positivity))
  filter_upwards [good] with x hx
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_right _ _),?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ha).exists
  filter_upwards [hx k] with n hn
  apply max_lt _ ha
  change m - avg T f n x < a
  linarith only [hk,hn]

end Average

end CutOverlaps.History.Junction
end

/-! An all-radii comparison lemma for pointwise exponents. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {D a : ℝ} {F G : ℝ → ℝ}

def Exponent (F : ℝ → ℝ) (D : ℝ) :=
  Tendsto (fun r : ℝ => Real.log (F r) / Real.log r) (𝓝[>] 0) (𝓝 D)

theorem change_scale (h : Exponent F D) (ha : 0 < a) :
    Exponent (fun r => F (a*r)) D := by
  have m : Tendsto (fun r => a*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul a))
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ha hr
  have le := ((tendsto_const_nhds (x := Real.log a)).div_atBot
    Real.tendsto_log_nhdsGT_zero).add_const 1
  rw [zero_add] at le
  have lim := ((show Tendsto _ _ _ from h).comp m).mul le
  rw [mul_one] at lim
  refine lim.congr' ?_
  have s := m.eventually (Ioo_mem_nhdsGT zero_lt_one)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one),s] with r hr ar
  have u := (Real.log_neg hr.1 hr.2).ne
  have v := (Real.log_neg ar.1 ar.2).ne
  have e : Real.log a / Real.log r + 1 = Real.log (a*r) / Real.log r := by
    rw [Real.log_mul ha.ne' hr.1.ne',add_div,div_self u]
  simp only [Function.comp_apply,e]
  rw [←mul_div_assoc,div_mul_cancel₀ _ v]

theorem compare {a b : ℝ} (h : Exponent F D) (ha : 0 < a) (hb : 0 < b)
    (live : ∀ r > 0, 0 < F r)
    (bounds : ∀ r > 0, F (a*r) ≤ G r ∧ G r ≤ F (b*r)) : Exponent G D := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (change_scale h hb) (change_scale h ha)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr
    have e := bounds r hr.1
    have pos := (live _ (mul_pos ha hr.1)).trans_le e.1
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log pos e.2)
      (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with r hr
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right
    (Real.log_le_log (live _ (mul_pos ha hr.1)) (bounds _ hr.1).1)
    (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)

theorem multiply (h : Exponent F D) (fa : ∀ r > 0, 0 < F r) (ga : ∀ r > 0, 0 < G r)
    (l : Tendsto (fun r => G r / F r) (𝓝[>] 0) (𝓝 a)) (ha : 0 < a) : Exponent G D := by
  have lim := (show Tendsto _ _ _ from h).add
    ((l.log ha.ne').div_atBot Real.tendsto_log_nhdsGT_zero)
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.log_div (ga r hr).ne' (fa r hr).ne']
  ring

end Density

end CutOverlaps.History.Junction
end

/-! Countable exact observations. No assumption on the entropy of
the conditioning variable will be made. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

structure Report (Ω I : Type*) [MeasurableSpace Ω] where
  read : Ω → I
  row : ∀ i, MeasurableSet {x | read x = i}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

instance : CoeFun (Report Ω I) (fun _ => Ω → I) := ⟨Report.read⟩

def fibre (X : Report Ω I) (i : I) := {x | X x = i}

theorem fibre_m (X : Report Ω I) (i : I) : MeasurableSet (X.fibre i) := X.row i

theorem separate (X : Report Ω I) : Pairwise (Function.onFun Disjoint X.fibre) :=
  fun _ _ h => disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)

theorem cover (X : Report Ω I) : (⋃ i, X.fibre i) = univ :=
  eq_univ_of_forall (fun _ => mem_iUnion.mpr ⟨_,rfl⟩)

def pair (X : Report Ω I) (Y : Report Ω J) : Report Ω (I × J) where
  read x := (X x,Y x)
  row i := by
    obtain ⟨i,j⟩ := i
    simp only [Prod.mk.injEq]
    exact (X.row i).inter (Y.row j)

def pull (X : Report Ω I) {g : Δ → Ω} (mg : Measurable g) : Report Δ I where
  read x := X (g x)
  row i := mg (X.row i)

def point [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I} (m : Measurable g) :
    Report Ω I := ⟨g,fun i => m (measurableSet_singleton i)⟩

def mass (μ : Measure Ω) (X : Report Ω I) (i : I) := μ.real (X.fibre i)

def info (μ : Measure Ω) (X : Report Ω I) (x : Ω) := bits (mass μ X (X x))

def H (μ : Measure Ω) (X : Report Ω I) := ∫ x, info μ X x ∂μ

def FiniteCost (μ : Measure Ω) (X : Report Ω I) := Integrable (info μ X) μ

theorem nn (μ : Measure Ω) (X : Report Ω I) (i : I) : 0 ≤ mass μ X i := measureReal_nonneg

variable [Countable I]

theorem observe (X : Report Ω I) (P : I → Prop) : MeasurableSet {x | P (X x)} := by
  have e : {x | P (X x)} = ⋃ i : {i // P i}, X.fibre i := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨⟨_,hx⟩,rfl⟩,fun hx => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      change P (X x)
      rw [show X x = i.val from hi]
      exact i.property⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => X.row _

def post (X : Report Ω I) (f : I → J) : Report Ω J where
  read x := f (X x)
  row j := X.observe fun i => f i = j

theorem measurable (X : Report Ω I) [MeasurableSpace J] (g : I → J) :
    Measurable (fun x => g (X x)) := fun U _ => X.observe (fun i => g i ∈ U)

theorem info_m (μ : Measure Ω) (X : Report Ω I) : Measurable (info μ X) :=
  X.measurable (fun i => bits (mass μ X i))

omit [Countable I] in
theorem split (X : Report Ω I) (g : I → ℝ) (i : I) :
    (∫ x in X.fibre i, g (X x) ∂μ) = mass μ X i * g i := by
  have eq : EqOn (fun x => g (X x)) (fun _ => g i) (X.fibre i) :=
    fun _ hx => congrArg g hx
  rw [setIntegral_congr_fun (X.fibre_m i) eq,setIntegral_const,smul_eq_mul]
  rfl

theorem sum [IsFiniteMeasure μ] (X : Report Ω I) {g : I → ℝ}
    (h : Integrable (fun x => g (X x)) μ) :
    HasSum (fun i => mass μ X i * g i) (∫ x, g (X x) ∂μ) := by
  have r := hasSum_integral_iUnion X.fibre_m X.separate
    (h.integrableOn (s := ⋃ i, X.fibre i))
  change HasSum (fun i => ∫ x in X.fibre i, g (X x) ∂μ) _ at r
  simpa only [X.cover,setIntegral_univ,X.split g] using r

theorem int_of_sum [IsFiniteMeasure μ] (X : Report Ω I) {g : I → ℝ}
    (nn : ∀ i, 0 ≤ g i) (h : Summable (fun i => mass μ X i * g i)) :
    Integrable (fun x => g (X x)) μ := by
  have localInt (i : I) : IntegrableOn (fun x => g (X x)) (X.fibre i) μ :=
    (integrable_const (g i)).integrableOn.congr_fun
      (fun _ hx => congrArg g (Eq.symm hx)) (X.row i)
  have b : Summable (fun i => ∫ x in X.fibre i, ‖g (X x)‖ ∂μ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _),X.split g] using h
  simpa only [X.cover,integrableOn_univ] using
    integrableOn_iUnion_of_summable_integral_norm localInt b

variable [IsProbabilityMeasure μ]

theorem total (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    HasSum (mass μ X) 1 := by
  simpa using X.sum (g := fun _ => 1) (μ := μ) (integrable_const _)

omit [Countable I] in
theorem bits_nn (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) (i : I) :
    0 ≤ bits (mass μ X i) := bits_nonneg measureReal_nonneg measureReal_le_one

theorem live (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    ∀ᵐ x ∂μ, 0 < mass μ X (X x) := by
  have h : ∀ᵐ x ∂μ, ∀ i, X x = i → 0 < mass μ X i := by
    apply ae_all_iff.mpr
    intro i
    by_cases pos : 0 < mass μ X i
    · exact Eventually.of_forall fun _ _ => pos
    have hz : μ (X.fibre i) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (le_of_not_gt pos) measureReal_nonneg)
    have stop : ∀ᵐ x ∂μ, X x ≠ i := ae_iff.mpr (by simpa only [ne_eq,not_not,fibre] using hz)
    exact stop.mono fun _ e h => (e h).elim
  exact h.mono fun _ h => h _ rfl

end Report

end CutOverlaps.History.Junction
end

/-! A simultaneous weak bound for the reverse ratio on all bounded
positive radii. The exceptional set need not be measurable. -/

noncomputable section
open MeasureTheory Set Metric Besicovitch
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem maximal (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] :
    ∃ N : ℕ, ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] (B : Set X) (R : ℝ) (c : ℝ≥0∞),
      (∀ x ∈ B, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ν (closedBall x r) ≤ c * μ (closedBall x r)) →
      ν B ≤ N * c := by
  obtain ⟨N,τ,hτ,hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  refine ⟨N,?_⟩
  intro μ ν _ B R c bad
  choose r pos le low using (fun x : B => bad x.val x.property)
  let q : BallPackage B X := ⟨Subtype.val,r,pos,R,le⟩
  obtain ⟨u,disj,cover⟩ := exist_disjoint_covering_families hτ hN q
  let D (i : B) := closedBall (q.c i) (q.r i)
  have family (i : Fin N) : ν (⋃ j ∈ u i, ball (q.c j) (q.r j)) ≤ c := by
    have ct : (u i).Countable := (disj i).countable_of_nonempty_interior fun j _ =>
      (nonempty_ball.mpr (pos j)).mono ball_subset_interior_closedBall
    haveI : Countable (u i) := ct.to_subtype
    have sep : Pairwise (Function.onFun Disjoint (fun j : u i => D j.val)) :=
      fun _ _ ne => disj i (Subtype.property _) (Subtype.property _) (fun e => ne (Subtype.ext e))
    have sum : ∑' j : u i, μ (D j.val) ≤ 1 := by
      rw [←measure_iUnion sep (fun _ => isClosed_closedBall.measurableSet)]
      exact prob_le_one
    have inc : (⋃ j ∈ u i, ball (q.c j) (q.r j)) ⊆ ⋃ j : u i, D j.val := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hj,hit⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,ball_subset_closedBall hit⟩
    apply (measure_mono inc).trans
    rw [measure_iUnion sep (fun _ => isClosed_closedBall.measurableSet)]
    refine (ENNReal.tsum_le_tsum (fun j : u i => low j.val)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul_right sum c).trans_eq (mul_one _)
  have sub : B ⊆ range q.c := fun x hx => ⟨⟨x,hx⟩,rfl⟩
  refine (measure_mono (sub.trans cover)).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum family).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end CutOverlaps.History.Junction
end

/-! Shifted conditional law, expressed again in the original
coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

def advance [MeasurableEq X] (mu : Measurable U) {T B : Ω → Ω} (forwards : MeasurePreserving T μ μ)
    (backwards : MeasurePreserving B μ μ) (right : Function.RightInverse B T) :
    Conditional μ (U ∘ T) where
  row := (K.row.map B).comap T forwards.measurable
  prob := by
    haveI : IsMarkovKernel (K.row.map B) := Kernel.IsMarkovKernel.map _ backwards.measurable
    infer_instance
  fixed := by
    intro x y h
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.map_apply _ backwards.measurable,
      Kernel.map_apply _ backwards.measurable,K.fixed h]
  fibre := by
    filter_upwards [forwards.quasiMeasurePreserving.ae K.fibre] with x h
    rw [Kernel.comap_apply,Kernel.map_apply _ backwards.measurable]
    change ∀ᵐ y ∂(K.row (T x)).map B, U (T y) = U (T x)
    exact (ae_map_iff backwards.measurable.aemeasurable (by
      exact measurableSet_eq_fun (mu.comp forwards.measurable) measurable_const)).mpr
      (h.mono fun y hy => by rw [right y]; exact hy)
  total := by
    intro g mg
    simp only [Kernel.comap_apply,Kernel.lintegral_map _ backwards.measurable _ mg]
    exact (forwards.lintegral_comp ((mg.comp backwards.measurable).lintegral_kernel (κ := K.row))).trans
      ((K.total (mg.comp backwards.measurable)).trans (backwards.lintegral_comp mg))

end Conditional

end CutOverlaps.History.Junction
end

/-! A countable pi-system justifies one full-measure event for all
subsequent ball comparisons, including random radii. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional
open MeasurableSpace

theorem together [CountablyGenerated X] {f g : Ω → Measure X}
    [∀ x, IsFiniteMeasure (f x)]
    (h : ∀ s : Set X, MeasurableSet s → ∀ᵐ x ∂μ, f x s = g x s) : f =ᵐ[μ] g := by
  let G := countableGeneratingSet X
  haveI : Countable G := (countable_countableGeneratingSet (α := X)).to_subtype
  let F := fun s : Finset G => {x : X | ∀ i ∈ s, x ∈ (i.val : Set X)}
  have mf (s : Finset G) : MeasurableSet (F s) := by
    simp only [F,setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_countableGeneratingSet i.property
  have pi : IsPiSystem (range F) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp only [F,mem_setOf_eq,mem_inter_iff,Finset.mem_union]
    exact ⟨fun a => ⟨fun i hi => a i (.inl hi),fun i hi => a i (.inr hi)⟩,
      fun a i hi => hi.elim (a.1 i) (a.2 i)⟩
  have gen : (inferInstance : MeasurableSpace X) = generateFrom (range F) := by
    refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨s,rfl⟩; exact mf s))
    have sub : G ⊆ range F := by
      intro s hs
      exact ⟨{⟨s,hs⟩},by ext; simp only [F,mem_setOf_eq,Finset.mem_singleton,forall_eq]⟩
    exact (generateFrom_countableGeneratingSet (α := X)).ge.trans (generateFrom_mono sub)
  filter_upwards [ae_all_iff.mpr (fun s => h _ (mf s)),h _ MeasurableSet.univ] with x hx hu
  exact ext_of_generate_finite _ gen pi (by rintro _ ⟨s,rfl⟩; exact hx s) hu

end Conditional

end CutOverlaps.History.Junction
end

/-! Reversibility and the tower identity, proved with nonnegative
tests. Fibre containment suffices for comparing observations. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

def avg (f : Ω → ℝ≥0∞) (x : Ω) := ∫⁻ y, f y ∂K.row x

theorem avg_m (mf : Measurable f) : Measurable (K.avg f) := mf.lintegral_kernel

theorem same {x y : Ω} (f : Ω → ℝ≥0∞) (e : U x = U y) : K.avg f x = K.avg f y :=
  by rw [avg,avg,K.fixed e]

theorem replace (mf : Measurable f) (mg : Measurable g)
    (h : ∀ x y, U x = U y → f x = f y) :
    (∫⁻ x, f x * g x ∂μ) = ∫⁻ x, f x * K.avg g x ∂μ := by
  rw [←K.total (mf.mul mg)]
  apply lintegral_congr_ae
  filter_upwards [K.fibre] with x hx
  rw [avg,←lintegral_const_mul _ mg]
  exact lintegral_congr_ae (hx.mono fun y e => congrArg (· * g y) (h y x e))

theorem exchange (mf : Measurable f) (mg : Measurable g) :
    (∫⁻ x, f x * K.avg g x ∂μ) = ∫⁻ x, K.avg f x * g x ∂μ := by
  simp_rw [mul_comm (f _)]
  rw [K.replace (K.avg_m mg) mf (fun _ _ => K.same _),
    K.replace (K.avg_m mf) mg (fun _ _ => K.same _)]
  exact lintegral_congr fun _ => mul_comm _ _

variable [IsProbabilityMeasure μ]

theorem tower (L : Conditional μ V) (refines : ∀ x y, V x = V y → U x = U y)
    (mf : Measurable f) (mg : Measurable g) (known : ∀ x y, V x = V y → f x = f y) :
    K.avg (fun x => f x * g x) =ᵐ[μ] K.avg (fun x => f x * L.avg g x) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (K.avg_m (mf.mul mg))
    (K.avg_m (mf.mul (L.avg_m mg))) ?_
  intro s ms _
  let a : Ω → ℝ≥0∞ := s.indicator (fun _ => 1)
  have ma : Measurable a := measurable_const.indicator ms
  have e (k : Ω → ℝ≥0∞) : (∫⁻ x in s, k x ∂μ) = ∫⁻ x, a x * k x ∂μ := by
    rw [←lintegral_indicator ms]
    exact lintegral_congr fun x => by simp [a,Set.indicator_apply]
  rw [e,e,K.exchange ma (mf.mul mg),K.exchange ma (mf.mul (L.avg_m mg))]
  simp only [←mul_assoc]
  apply L.replace ((K.avg_m ma).mul mf) mg
  intro x y h
  rw [K.same a (refines x y h),known x y h]

end Conditional

end CutOverlaps.History.Junction
end

/-! A direct first-moment ergodic theorem. The negative deviations
are bounded by the mean and the integrals of the two tails are equal.
Restriction to any fixed positive event retains convergence in mean. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

open Drift
namespace Average
variable {T : Ω → Ω} {f : Ω → ℝ} [IsProbabilityMeasure μ]

theorem int_avg (h : MeasurePreserving T μ μ) (it : Integrable f μ) (n : ℕ) :
    Integrable (avg T f n) μ := (total_integrable h it n).div_const _

theorem mean (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ) (nn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫ x, |avg T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  let c := ∫ y, f y ∂μ
  have c0 : 0 ≤ c := integral_nonneg nn
  let g := fun n x => max (c - avg T f n x) 0
  have ig (n : ℕ) : Integrable (g n) μ := by
    have ia := int_avg erg.toMeasurePreserving it n
    have e : g n = fun x => ((c - avg T f n x) + |c - avg T f n x|)/2 := by
      funext x
      unfold g
      rcases le_total (c - avg T f n x) 0 with le|ge
      · rw [max_eq_right le,abs_of_nonpos le]
        ring
      rw [max_eq_left ge,abs_of_nonneg ge]
      ring
    have id : Integrable (fun x => c - avg T f n x) μ := (integrable_const _).sub ia
    rw [e]
    exact (id.add id.abs).div_const _
  have small : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    have d := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℝ))
      (fun _ => c) (fun n => (ig n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => show ‖g n x‖ ≤ c from by
        have pos : 0 ≤ avg T f n x := div_nonneg
          (Finset.sum_nonneg (fun i _ => nn _)) (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g n x from le_max_right _ _)]
        exact max_le (sub_le_self _ pos) c0)
      (lower_all erg mf it nn)
    simpa only [integral_zero] using d
  have lim : Tendsto (fun n => 2 * ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul 2
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have e : (fun x => |avg T f n x - c|) =
      fun x => 2 * g n x + (avg T f n x - c) := by
    funext x
    unfold g
    rcases le_total (avg T f n x) c with le|ge
    · rw [abs_of_nonpos (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr ge),max_eq_right (sub_nonpos.mpr ge)]
    ring
  have ia := int_avg erg.toMeasurePreserving it n
  have ic : Integrable (fun x => avg T f n x - c) μ := ia.sub (integrable_const _)
  change _ = ∫ x, |avg T f n x - c| ∂μ
  rw [e,integral_add ((ig n).const_mul 2) ic,integral_const_mul,
    integral_sub ia (integrable_const _),average_integral erg.toMeasurePreserving mf it n hn,
    integral_const,probReal_univ,one_smul]
  exact (add_zero _).symm.trans (by rw [sub_self])

theorem on_event (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) {B : Set Ω} (live : μ B ≠ 0) :
    Tendsto (fun n => ∫ x, avg T f n x ∂ProbabilityTheory.cond μ B)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let ν := ProbabilityTheory.cond μ B
  let c := ∫ x, f x ∂μ
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure live
  have lim := (mean erg mf it nn).const_mul (μ.real B)⁻¹
  rw [mul_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  have ia : Integrable (avg T f n) ν := (int_avg erg.toMeasurePreserving it n).restrict.smul_measure
    (ENNReal.inv_ne_top.mpr live)
  have sub : (∫ x, avg T f n x ∂ν) - c = ∫ x, avg T f n x - c ∂ν := by
    rw [integral_sub ia (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [sub]
  apply (norm_integral_le_integral_norm _).trans
  change (∫ x, ‖avg T f n x - c‖ ∂(μ B)⁻¹ • μ.restrict B) ≤ _
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  have ii : Integrable (fun x => |avg T f n x - c|) μ :=
    ((int_avg erg.toMeasurePreserving it n).sub (integrable_const c)).abs
  exact setIntegral_le_integral ii (Eventually.of_forall fun _ => abs_nonneg _)

end Average

end CutOverlaps.History.Junction
end

/-! On its own typical points, a dominated measure and its reference
measure have the same exact exponent. No bounded density is required. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {x : X}
    {ν μ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ}

theorem support_open (s : x ∈ μ.support) (r : ℝ) (hr : 0 < r) :
    0 < μ.real (ball x r) :=
  ENNReal.toReal_pos (((Measure.mem_support_iff_forall x).mp s _
    (ball_mem_nhds x hr)).ne') (measure_ne_top _ _)

theorem support_closed (s : x ∈ μ.support) (r : ℝ) (hr : 0 < r) :
    0 < μ.real (closedBall x r) :=
  (support_open s r hr).trans_le (measureReal_mono ball_subset_closedBall)

theorem closed_iff (s : x ∈ μ.support) :
    Exponent (fun r => μ.real (closedBall x r)) D ↔
      Exponent (fun r => μ.real (ball x r)) D := by
  constructor
  · intro h
    apply compare h (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1 by norm_num)
      (support_closed s)
    intro r hr
    rw [one_mul]
    exact ⟨measureReal_mono (closedBall_subset_ball (by linarith)),
      measureReal_mono ball_subset_closedBall⟩
  intro h
  apply compare h (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num) (support_open s)
  intro r hr
  rw [one_mul]
  exact ⟨measureReal_mono ball_subset_closedBall,
    measureReal_mono (closedBall_subset_ball (by linarith))⟩

variable [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem transfer (ac : ν ≪ μ) (e : Ball.Exact ν D) :
    ∀ᵐ x ∂ν, Exponent (fun r => μ.real (ball x r)) D := by
  filter_upwards [e,Measure.support_mem_ae,
    ac.ae_le (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae),
    Besicovitch.ae_tendsto_rnDeriv μ ν,Measure.rnDeriv_pos' ac,μ.rnDeriv_lt_top ν]
    with x hx sv sm lim pos fin
  have l := (ENNReal.continuousAt_toReal fin.ne).tendsto.comp lim
  simp only [Function.comp_def,ENNReal.toReal_div] at l
  apply (closed_iff sm).mp
  exact multiply ((closed_iff sv).mpr hx) (support_closed sv)
    (support_closed sm) l (ENNReal.toReal_pos pos.ne' fin.ne)

end Density

end CutOverlaps.History.Junction
end
