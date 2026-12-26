import CutOverlaps.JunctionFiniteWords
import Mathlib.Analysis.Subadditive

/-! Adding the past lowers the entropy of a block by a sublinear
amount, including after conditioning on its coded point. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

def byPoint (p : Law A) (h : MetricFactor S F) :=
  Conditional.given p.μ h.measurable

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] in
theorem splice_right (x y : Path A) (n : ℕ) :
    reading A n (splice 0 (x,y)) = reading A n y := by
  change chunk n _ = chunk n _
  apply congrArg List.ofFn
  funext i
  simp [splice]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem splice_past (x y : Path A) : past (splice 0 (x,y)) = past x := by
  funext i
  change splice 0 (x,y) (-(i:ℤ)-1) = x (-(i:ℤ)-1)
  simp [splice,show -(i:ℤ)-1 < 0 by omega]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] [Countable A]
    [MeasurableSingletonClass A] in
include h in
theorem splice_future (x y : Path A) : F (splice 0 (x,y)) = F y :=
  h.causal _ _ (by funext i; simp [splice])

variable {p} (c : Report.FiniteCost p.μ (letter A))
include c

theorem with_past : Tendsto (fun n =>
    (byPoint p h).entropy (reading A n)/n - (rows p h).entropy (reading A n)/n)
    atTop (𝓝 0) := by
  refine WordInfo.loss (U := fun _ => F) (V := fun _ => signal F)
    (fun _ => byPoint p h) (fun _ => rows p h) c (fun _ => 0)
    (fun _ _ _ e => (Prod.mk.inj e).2) ?_
  intro n k
  exact (byPoint p h).saving_small (rows p h) (reading A n) (measurable_splice 0)
    (splice_future h) (fun x y => splice_right x y n)
    (fun x y z e => by simp only [signal,splice_past,splice_future h,e]) k

theorem from_plain (S : Similarities A E) : Tendsto (fun n =>
    Report.H p.μ (reading A n)/n - (rows p (zero S)).entropy (reading A n)/n)
    atTop (𝓝 0) := by
  refine WordInfo.loss (U := fun _ _ => ()) (V := fun _ => signal (fun _ => (0:E)))
    (fun _ => Conditional.plain p.μ) (fun _ => rows p (zero S)) c (fun _ => 0)
    (fun _ _ _ _ => rfl) ?_
  intro n k
  exact (Conditional.plain p.μ).saving_small (rows p (zero S)) (reading A n)
    (measurable_splice 0) (fun _ _ => rfl) (fun x y => splice_right x y n)
    (fun x y z _ => by simp only [signal,splice_past]) k

theorem slope : Tendsto (fun n => (rows p h).entropy (reading A n)/n) atTop
    (𝓝 (uncertainty p h)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [block_entropy h c,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne']

theorem point_slope : Tendsto (fun n => (byPoint p h).entropy (reading A n)/n)
    atTop (𝓝 (uncertainty p h)) := by
  simpa only [sub_add_cancel,zero_add] using (with_past h c).add (slope h c)

theorem raw_slope (S : Similarities A E) : Tendsto
    (fun n => Report.H p.μ (reading A n)/n) atTop (𝓝 (uncertainty p (zero S))) := by
  simpa only [sub_add_cancel,zero_add] using (from_plain c S).add (slope (zero S) c)

end MetricFactor

end CutOverlaps.History.Junction
end

/-! The tail point costs sublinear information about the prefix.
Only the reverse domination is used, translated to the end of that
prefix. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

def byTail (n : ℕ) :=
  Conditional.given p.μ (h.measurable.comp (measurable_shift (n:ℤ)))

omit [Nonempty A] in
theorem splice_left (x y : Path A) (n : ℕ) :
    reading A n (splice n (x,y)) = reading A n x := by
  change chunk n _ = chunk n _
  apply congrArg List.ofFn
  funext i
  simp [splice,i.isLt]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] [Countable A]
    [MeasurableSingletonClass A] in
include h in
theorem splice_tail (x y : Path A) (n : ℕ) :
    F (shift n (splice n (x,y))) = F (shift n y) := by
  apply h.causal
  funext i
  simp [splice,shift]

variable {p} (c : Report.FiniteCost p.μ (letter A))
include c

theorem tail_loss : Tendsto (fun n =>
    Report.H p.μ (reading A n)/n - (byTail p h n).entropy (reading A n)/n)
    atTop (𝓝 0) := by
  refine WordInfo.loss (U := fun _ _ => ()) (V := fun n => F ∘ shift n)
    (fun _ => Conditional.plain p.μ) (fun n => byTail p h n) c id (fun _ _ _ _ => rfl) ?_
  intro n k
  have l := (Conditional.plain p.μ).saving_small (byTail p h n) (reading A n)
    ((measurable_splice n).comp measurable_swap) (fun _ _ => rfl)
    (fun x y => splice_left y x n)
    (fun x y z _ => by simp only [Function.comp_apply,Prod.swap_prod_mk,splice_tail h]) k
  rw [←Measure.map_map (measurable_splice n) measurable_swap,Measure.prod_swap] at l
  exact l

theorem tail_slope : Tendsto (fun n => (byTail p h n).entropy (reading A n)/n)
    atTop (𝓝 (uncertainty p (zero S))) := by
  simpa only [sub_sub_cancel,sub_zero] using (raw_slope c S).sub (tail_loss h c)

end MetricFactor

end CutOverlaps.History.Junction
end

/-! If a countable label supplements a coarser observation to
decode another observation, its entropy pays for the loss of
conditioning. Only an almost-sure decoding is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

variable [Countable J] (T : Report Ω J)

theorem pair_left (c : Report.FiniteCost μ R) (t : Report.FiniteCost μ T) :
    K.entropy R ≤ K.entropy (R.pair T) := by
  apply integral_mono_ae (K.cost R c).1 (K.cost _ (Report.combined c t).1).1
  filter_upwards [K.positive (R.pair T)] with x hx
  exact Report.bits_le hx (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ e => congrArg Prod.fst e))

variable [Nonempty Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]

theorem decode_ae (m : Measurable U) (c : Report.FiniteCost μ R) (t : Report.FiniteCost μ T)
    {P : Ω → Prop} (good : ∀ᵐ x ∂μ, P x)
    (e : ∀ x y, P x → P y → U y = U x → T y = T x → V y = V x) :
    K.entropy R ≤ Report.H μ T + L.entropy R := by
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel J
  let Z := fun x => (U x,T x)
  have mZ : Measurable Z := m.prodMk (T.measurable id)
  let M := given μ mZ
  have a := K.chain M R T c t (fun _ _ => by simp only [Z,Prod.mk.injEq])
  have b : M.entropy R ≤ L.entropy R := by
    apply M.refine L R c
    filter_upwards [good,M.row_ae good,M.fibre] with x gx ex hx
    exact (hx.and ex).mono fun y hy =>
      e x y gx hy.2 (Prod.mk.inj hy.1).1 (Prod.mk.inj hy.1).2
  exact (K.pair_left R T c t).trans (a.trans_le (add_le_add (K.cost T t).2 b))

end Conditional

end CutOverlaps.History.Junction
end

/-! The trivial common field makes the state hull unique. Every
positive letter preserves the genuine affine span of the law. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace IntegrableWords
open Similarities CommonStates.Readout
variable [Countable A] [MeasurableSingletonClass A] (d : IntegrableWords p S)
include d

omit [Countable A] [MeasurableSingletonClass A] in
theorem single {s : ℕ} (hs : s ∈ p.active) :
    p.cell s =ᵐ[p.μ] (univ : Set (Path A)) := by
  let L := p.left ⁻¹' {s}
  let R := p.right ⁻¹' {s}
  have e : CommonEvent p.pair (Prod.fst ⁻¹' L) := by
    refine ⟨L,R,p.left_m (measurableSet_singleton _),p.right_m (measurableSet_singleton _),
      EventuallyEq.rfl,?_⟩
    filter_upwards [(greatest p.pair).agree] with x hx
    exact propext (show (greatest p.pair).left x.1 = s ↔
      (greatest p.pair).right x.2 = s by rw [hx])
  rcases d.trivial _ e with z|full
  · have a : p.cell s =ᵐ[p.μ] (∅ : Set (Path A)) :=
      ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable z
    exact False.elim (hs ((measure_congr a).trans measure_empty))
  exact ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable full

omit [Countable A] [MeasurableSingletonClass A] in
theorem single_hull {s : ℕ} (hs : s ∈ p.active) : p.room S.Y s = S.carrier p := by
  have e : p.atState s = p.μ := by
    rw [Law.atState,ProbabilityTheory.cond,measure_congr (d.single hs),
      Measure.restrict_congr_set (d.single hs),Measure.restrict_univ,measure_univ,
      inv_one,one_smul]
  rw [Law.room,e]
  rfl

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem preserves (a : A) : spaces (S.f a) (S.carrier p) = S.carrier p := by
  obtain ⟨x,hx,edge,src,dst⟩ := p.witness (d.positive a)
    (p.edge_ae.and (p.active_ae.and (p.erg.toMeasurePreserving.quasiMeasurePreserving.ae
      p.active_ae)))
  have e := (geometry p S.code S.measurable).1 _ _ _ edge
  change spaces (S.f (x 0)) (p.room S.Y (p.state (shift 1 x))) = p.room S.Y (p.state x) at e
  rwa [show x 0 = a from hx,d.single_hull src,d.single_hull dst] at e

theorem maps_carrier (w : List A) {z : E} (hz : z ∈ S.carrier p) :
    points S.f w z ∈ S.carrier p := by
  induction w with
  | nil => exact hz
  | cons a w ih =>
    have q : S.f a (points S.f w z) ∈ spaces (S.f a) (S.carrier p) :=
      AffineSubspace.mem_map.mpr ⟨_,ih,rfl⟩
    rw [d.preserves] at q
    exact q

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Ordinary entropy rates of the countable exact maps. The
carrier may be a proper affine subspace of the ambient space. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace IntegrableWords
open Similarities CommonStates.Readout
variable [Countable A] [MeasurableSingletonClass A] (d : IntegrableWords p S)
include d

variable {V : Submodule ℝ E}

omit d [Countable A] [MeasurableSingletonClass A] in
theorem project_word (v : S.stable p V) (w : List A) {x y : E} (h : x - y ∈ V) :
    points S.f w x - points S.f w y ∈ V := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    rw [←v.2 a]
    exact Submodule.mem_map.mpr ⟨_,ih,(S.f a).toAffineMap.linearMap_vsub _ _⟩

theorem observable_paid (V : Submodule ℝ E) (n : ℕ) :
    Report.FiniteCost p.μ (S.observable p V n) := by
  refine (Report.finer (Y := S.observable p V n) (WordInfo.finite d.paid n) ?_).1
  exact ae_of_all _ fun _ => ae_of_all _ fun _ e =>
    congrArg (S.select (S.carrier p) V) e

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem compose (v : S.stable p V) {u w u' w' : List A}
    (a : S.agrees (S.carrier p) V u u') (b : S.agrees (S.carrier p) V w w') :
    S.agrees (S.carrier p) V (u ++ w) (u' ++ w') := by
  intro z hz
  have l := project_word v u (b z hz)
  have r := a _ (d.maps_carrier w' hz)
  have t := V.add_mem l r
  rw [sub_add_sub_cancel] at t
  unfold points
  rw [move_append,move_append]
  exact t

theorem subadditive (v : S.stable p V) : Subadditive (S.entropy p V) := by
  intro n m
  have c := Report.combined (d.observable_paid V n)
    (Report.cost_pull (p.moves n) (d.observable_paid V m))
  have a : Report.H p.μ (S.observable p V (n+m)) ≤ Report.H p.μ (S.observable p V n) +
      Report.H p.μ (S.observable p V m) := by
    rw [←Report.h_pull (p.moves n) (S.observable p V m)]
    refine le_trans (Report.finer c.1 ?_).2 c.2
    refine ae_of_all _ fun x => ae_of_all _ fun y e => ?_
    rw [S.observe_eq,chunk_add,chunk_add]
    exact d.compose v ((S.observe_eq _ _ _ _ _).mp (congrArg Prod.fst e))
      ((S.observe_eq _ _ _ _ _).mp (congrArg Prod.snd e))
  unfold Similarities.entropy
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right a log_two_pos.le

omit d [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded_below (p : Law A) (S : Similarities A E) (V : Submodule ℝ E) :
    BddBelow (range fun n : ℕ => S.entropy p V n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (mul_nonneg (integral_nonneg (fun _ => Report.bits_nn _ _ _))
    log_two_pos.le) (Nat.cast_nonneg _)

theorem speed_limit (v : S.stable p V) :
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.speed p V)) := by
  have l := (d.subadditive v).tendsto_lim (bounded_below p S V)
  rw [Similarities.speed,l.limUnder_eq]
  exact l

theorem price (v : S.stable p V) {n : ℕ} (pos : 0 < n) :
    S.speed p V ≤ S.entropy p V n / n := by
  have l := (d.subadditive v).tendsto_lim (bounded_below p S V)
  rw [Similarities.speed,l.limUnder_eq]
  exact (d.subadditive v).lim_le_div (bounded_below p S V) pos.ne'

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Coding the output point by the exact quotient map and the
tail point. The equality test need hold only on the true carrier. -/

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

omit d [Nonempty A] [BorelSpace E] in
theorem coded_from_tail (v : S.stable p V) (n : ℕ) (x y : Path A)
    (inside : S.Y (shift n x) ∈ S.carrier p)
    (tail : S.project V (shift n y) = S.project V (shift n x))
    (e : S.observable p V n y = S.observable p V n x) :
    S.project V y = S.project V x := by
  have l := project_word v (chunk n y) (projection_eq.mp tail)
  have r := (S.observe_eq p V n y x).mp e _ inside
  have q := V.add_mem l r
  rw [sub_add_sub_cancel] at q
  apply projection_eq.mpr
  rw [S.code.iterate y n,S.code.iterate x n]
  exact q

theorem decode_cost (v : S.stable p V) (n : ℕ) :
    let h := Similarities.projected d.bounded v.2
    (MetricFactor.byTail p h n).entropy (reading A n) ≤ Report.H p.μ (S.observable p V n) +
      (MetricFactor.byPoint p h).entropy (reading A n) := by
  have g : ∀ᵐ x ∂p.μ, S.Y (shift n x) ∈ S.carrier p :=
    (p.moves n).quasiMeasurePreserving.ae
      ((ae_of_ae_map S.measurable.aemeasurable Measure.support_mem_ae).mono
        fun _ hx => subset_affineSpan ℝ _ hx)
  let h := Similarities.projected d.bounded v.2
  exact (MetricFactor.byTail p h n).decode_ae (MetricFactor.byPoint p h) (reading A n)
    (S.observable p V n) ((S.project_m V).comp (measurable_shift _))
    (WordInfo.finite d.paid n) (d.observable_paid V n) g
    (fun x y hx _ => coded_from_tail v n x y hx)

theorem entropy_bound (v : S.stable p V) : Trip.chi p S.ρ * S.D p V ≤ S.speed p V := by
  let h := Similarities.projected d.bounded v.2
  have l := ((MetricFactor.tail_slope h d.paid).sub
    (MetricFactor.point_slope h d.paid)).mul_const (Real.log 2)
  have e : Trip.chi p S.ρ * S.D p V = (MetricFactor.uncertainty p (MetricFactor.zero S) -
      MetricFactor.uncertainty p h) * Real.log 2 := by
    rw [D_eq p h,MetricFactor.dimension,mul_div_cancel₀ _ d.positive_chi.ne']
  rw [e]
  refine le_of_tendsto_of_tendsto l (d.speed_limit v) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [←sub_div,←mul_div_right_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add.mpr (d.decode_cost v n)) log_two_pos.le) (Nat.cast_nonneg _)

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! The first line of the information estimates and both general
upper bounds, in natural units. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def information (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) :=
  (Report.H p.μ (reading A n) -
    (Conditional.given p.μ (S.project_m V)).entropy (reading A n)) * Real.log 2

end Similarities

namespace IntegrableWords
open Similarities MetricFactor
variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

theorem mutual_rate (v : S.stable p V) :
    Tendsto (fun n => S.information p V n / n) atTop (𝓝 (Trip.chi p S.ρ * S.D p V)) := by
  let h := Similarities.projected d.bounded v.2
  have l := ((raw_slope d.paid S).sub (point_slope h d.paid)).mul_const (Real.log 2)
  rw [D_eq p h,MetricFactor.dimension,mul_div_cancel₀ _ d.positive_chi.ne']
  apply l.congr'
  filter_upwards with n
  rw [←sub_div,←mul_div_right_comm]
  rfl

theorem lower_bound (v : S.stable p V) {a : ℝ} (e : a ∈ S.ordinary p V) : S.D p V ≤ a := by
  obtain ⟨W,le,w,rfl⟩ := e
  have r := (d.rank v w le).2
  have h := (le_div_iff₀ d.positive_chi).mpr
    ((mul_comm _ _).trans_le (d.entropy_bound w))
  exact (sub_le_iff_le_add.mp r).trans (add_le_add le_rfl h)

theorem saturated_score (w : S.stable p W) (le : V ≤ W)
    (sat : S.D p V - S.D p W = Similarities.dimension W - Similarities.dimension V)
    (sharp : Trip.chi p S.ρ * S.D p W = S.speed p W) : S.D p V ∈ S.ordinary p V := by
  refine ⟨W,le,w,?_⟩
  rw [←sat,←sharp,mul_comm (Trip.chi p S.ρ),mul_div_cancel_right₀ _ d.positive_chi.ne',
    sub_add_cancel]

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! If a candidate minimum fails, one finds a positive-dimensional
quotient with strict dimension inequalities and a strictly positive
entropy gap. This is the strict-case reduction, independent of any
entropy growth theorem. -/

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

omit [Nonempty A] in
theorem zero_speed : S.speed p (S.carrier p).direction = 0 := by
  let V := (S.carrier p).direction
  have e (n : ℕ) (x y : Path A) :
      S.observable p V n x = S.observable p V n y := by
    rw [S.observe_eq]
    intro z hz
    exact (S.carrier p).vsub_mem_direction (d.maps_carrier _ hz) (d.maps_carrier _ hz)
  have f (n : ℕ) (x : Path A) : (S.observable p V n).fibre (S.observable p V n x) = univ :=
    eq_univ_of_forall fun y => e n y x
  have a (n : ℕ) : S.entropy p V n / n = 0 := by
    simp [Similarities.entropy,Report.H,Report.info,Report.mass,f,bits]
  change limUnder atTop (fun n : ℕ => S.entropy p V n / n) = 0
  simp_rw [a]
  exact tendsto_const_nhds.limUnder_eq

theorem maximal (v : S.stable p V) :
    ∃ W, V ≤ W ∧ S.stable p W ∧
      S.D p V - S.D p W = dimension W - dimension V ∧
      ∀ U, S.stable p U → W < U → S.D p W < dimension U - dimension W + S.D p U := by
  let good (n : ℕ) := ∃ W : Submodule ℝ E, V ≤ W ∧ S.stable p W ∧
    S.D p V - S.D p W = dimension W - dimension V ∧ Module.finrank ℝ W = n
  have h : good (Module.finrank ℝ V) := ⟨V,le_rfl,v,by simp,rfl⟩
  let n := Nat.findGreatest good (Module.finrank ℝ E)
  have q : good n := Nat.findGreatest_spec (Submodule.finrank_le V) h
  obtain ⟨W,le,w,sat,e⟩ := q
  refine ⟨W,le,w,sat,?_⟩
  intro U u lt
  have bound := (d.rank w u lt.le).2
  by_contra! bad
  have g : good (Module.finrank ℝ U) := ⟨U,le.trans lt.le,u,by linarith,rfl⟩
  have z : Module.finrank ℝ U ≤ n := Nat.le_findGreatest (Submodule.finrank_le U) g
  rw [←e] at z
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge z

theorem strict_gap (v : S.stable p V)
    (bad : ¬IsLeast (S.ordinary p V) (S.D p V)) :
    ∃ W, V ≤ W ∧ S.stable p W ∧ W < (S.carrier p).direction ∧
      (∀ U, S.stable p U → W < U → S.D p W < dimension U - dimension W + S.D p U) ∧
      Trip.chi p S.ρ * S.D p W < S.speed p W := by
  obtain ⟨W,le,w,sat,strict⟩ := d.maximal v
  have lt := (d.entropy_bound w).lt_of_ne (fun sharp => bad
    ⟨d.saturated_score w le sat sharp,fun _ => d.lower_bound v⟩)
  refine ⟨W,le,w,w.1.lt_of_ne ?_,strict,lt⟩
  intro z
  rw [z,d.zero_speed] at lt
  exact lt.not_ge (mul_nonneg d.positive_chi.le (d.nonnegative (z ▸ w)))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Restricting an ambient invariant kernel to the tangent space
of the support preserves the point information. This is true for the
conditional laws over the ambient projection, not just for a chosen
coordinate model inside the span. -/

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

omit d [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem carrier_ae (p : Law A) (S : Similarities A E) :
    ∀ᵐ x ∂p.μ, S.Y x ∈ S.carrier p :=
  (ae_of_ae_map S.measurable.aemeasurable Measure.support_mem_ae).mono
    fun _ hx => subset_affineSpan ℝ _ hx

omit d in
theorem h_le (le : V ⊓ (S.carrier p).direction ≤ W) (c : Report.FiniteCost p.μ (letter A)) :
    S.hV p V ≤ S.hV p W := by
  let L := Conditional.given p.μ (signal_m (S.project_m V))
  let K := Conditional.given p.μ (signal_m (S.project_m W))
  apply mul_le_mul_of_nonneg_right _ log_two_pos.le
  apply L.refine K (letter A) c
  filter_upwards [carrier_ae p S,L.fibre,L.row_ae (carrier_ae p S)] with x gx fx hx
  filter_upwards [fx,hx] with y fxy gy
  refine Prod.ext (Prod.mk.inj fxy).1 (projection_eq.mpr (le ?_))
  exact ⟨projection_eq.mp (Prod.mk.inj fxy).2,(S.carrier p).vsub_mem_direction gy gx⟩

theorem restrict_D (V : Submodule ℝ E) :
    S.D p V = S.D p (V ⊓ (S.carrier p).direction) := by
  have e : S.hV p V = S.hV p (V ⊓ (S.carrier p).direction) :=
    le_antisymm (h_le (S := S) (V := V) le_rfl d.paid)
      (h_le (S := S) (inf_le_left.trans inf_le_left) d.paid)
  rw [D,D,e]

theorem ambient (t : ∀ a, direction (S.f a) V = V) :
    Ball.Hausdorff ((S.measure p).map (proj V)) (S.D p (V ⊓ (S.carrier p).direction)) ∧
    Density.Fibre (S.measure p) (proj V) (S.D p ⊥ - S.D p (V ⊓ (S.carrier p).direction)) := by
  have h := Similarities.projected d.bounded t
  rw [←d.restrict_D,D_eq p h,S.D_bot p d.bounded]
  constructor
  · rw [Similarities.measure,Measure.map_map (proj V).continuous.measurable S.measurable]
    exact MetricFactor.exact h d
  exact (MetricFactor.fibres (MetricFactor.full d.bounded) h d
    (proj V).continuous.measurable (fun _ => rfl)).mono fun _ e => e.pointwise

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Ordinary invariant subspaces restrict to compatible families.
We keep the original endpoint-conditioned entropy in the final
formula and convert from bits to natural logarithms. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {s t : ℕ}

def bottom (S : Similarities A E) (p : Law A) : Family p S.Y S.f :=
  ⟨fun _ => ⊥,⟨fun _ _ => bot_le,fun _ a _ _ => by
    change (⊥ : Submodule ℝ E).map (S.f a).linear.toLinearMap = _
    rw [Submodule.map_bot],fun _ _ => rfl⟩⟩

def intersection (p : Law A) (t : ∀ a, direction (S.f a) V = V) :
    Family p S.Y S.f := by
  let U := fun i => if i ∈ p.active then V ⊓ (p.room S.Y i).direction else ⊥
  have val (i) (hi : i ∈ p.active) : U i = V ⊓ (p.room S.Y i).direction := if_pos hi
  refine ⟨U,⟨fun i hi => (val i hi).trans_le inf_le_right,?_,fun i hi => if_neg hi⟩⟩
  intro i a j edge
  rw [val i (p.route_left edge),val j (p.route_right edge)]
  change direction (S.f a) _ = _
  have e := (S.atlas p).tangent i a j edge
  change direction (S.f a) _ = _ at e
  exact ((Submodule.orderIsoMapComap (S.f a).linear).map_inf V
    (p.room S.Y j).direction).trans (congrArg₂ (· ⊓ ·) (t a) e)

omit [Nonempty A] in
theorem intersection_active (t : ∀ a, direction (S.f a) V = V) (hs : s ∈ p.active) :
    (intersection p t).val s = V ⊓ (p.room S.Y s).direction := if_pos hs

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSingletonClass A] in
theorem stable_trip (t : ∀ a, direction (S.f a) V = V) (p : Law A) (s : ℕ)
    (i : Trip p s) : direction ((S.onTrips p s).f i) V = V := by
  change direction (Trip.product S.f i.word) V = V
  rw [Trip.product_plane]
  suffices ∀ w, planes S.f w V = V from this i.word
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    change direction (S.f a) (planes S.f w V) = _
    rw [ih,t]

theorem endpoint_limit (S : Similarities A E) (V : Family p S.Y S.f) :
    Tendsto (fun n : ℕ => (S.scheme V).charge p.μ n * Real.log 2 / n)
      atTop (𝓝 (S.rate V)) := by
  simp only [mul_div_right_comm _ (Real.log 2)]
  exact (S.scheme V).unconditioned.mul_const _

end Similarities

end CutOverlaps.History.Junction
end
