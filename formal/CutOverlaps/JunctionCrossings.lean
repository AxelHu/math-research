import CutOverlaps.JunctionSavings

/-! A finite reindexing inequality. It keeps multiplicities of
possible ends and does not rely on a bounded alphabet. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

omit [MeasurableSpace A] in
theorem select_m {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {N : X → I} {f : I → X → Y} (mn : Measurable N) (mf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (N x) x) :=
  (measurable_from_prod_countable_right (f := Function.uncurry f) mf).comp (mn.prodMk measurable_id)

omit [MeasurableSpace A] in
theorem count_cost {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : I → Set X} (s : Finset I) (m : ∀ i ∈ s, MeasurableSet (F i))
    {W : X → ℝ} (iW : Integrable W μ)
    (h : ∀ x, ((s.filter (fun i => x ∈ F i)).card : ℝ) ≤ W x) :
    ∑ i ∈ s, μ.real (F i) ≤ ∫ x, W x ∂μ := by
  let f := fun i => (F i).indicator (1 : X → ℝ)
  have it (i) (hi : i ∈ s) : Integrable (f i) μ := (integrable_const (1:ℝ)).indicator (m i hi)
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => (integral_indicator_one
    (μ := μ) (m i hi)).symm))) ?_
  change ∑ i ∈ s, ∫ x, f i x ∂μ ≤ _
  rw [←integral_finset_sum s it]
  apply integral_mono (integrable_finset_sum s it) iW
  intro x
  simp only [f,Set.indicator,Pi.one_apply,Finset.sum_boole]
  exact h x

theorem fixed {F : ℕ → Set (Path A)} (s : Finset ℕ) (m : ∀ i ∈ s, MeasurableSet (F i))
    (q : Ladder g a) (nb : 0 ≤ b) {B : Set (Path A)} (mb : MeasurableSet B)
    (h : ∀ i ∈ s, ∀ x ∈ F i, x ∈ B ∧ g i x ∈ Icc t (t+b)) :
    ∑ i ∈ s, p.μ.real (F i) ≤ (1+b/a) * p.μ.real B := by
  refine le_trans (count_cost s m ((integrable_const (1+b/a)).indicator mb) ?_) ?_
  · intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact q.count nb fun i hi => (h _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hi).2).2
    have neg (i) (hi : i ∈ s) : x ∉ F i := fun z => hx (h _ hi _ z).1
    rw [Set.indicator_of_notMem hx,Finset.filter_false_of_mem neg,Finset.card_empty,Nat.cast_zero]
  rw [integral_indicator mb,setIntegral_const,smul_eq_mul,mul_comm]

end Flight

end CutOverlaps.History.Junction
end

/-! Recenter every possible crossing separately. Its density is
controlled by the integrable loss of the letter at the far side. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable {e : ℕ → ℤ} {w : Path A → ℝ} {ε : ℝ}

structure Facing (p : Law A) (a : ℝ) (g h : ℕ → Path A → ℝ) (e : ℕ → ℤ)
    (w : Path A → ℝ) : Prop where
  here : Ladder g a
  away : Ladder h a
  move : ∀ n, MeasurePreserving (shift (e n)) p.μ p.μ
  undo : ∀ n x, h n (shift (e n) x) = g n x
  grow : ∀ n x, g (n+1) x = g n x + w (shift (e (n+1)) x)
  nn : ∀ x, 0 ≤ w x
  meas : Measurable w
  cost : Integrable w p.μ

namespace Facing
variable (r : Facing p a g h e w)
include r

theorem end_range (pt : 0 ≤ t) (x : Path A) :
    g (hit g t x) x ∈ Icc t (t + w (shift (e (hit g t x)) x)) := by
  refine ⟨r.here.reaches t x,?_⟩
  cases l : hit g t x with
  | zero => rw [r.here.start]; exact add_nonneg pt (r.nn _)
  | succ n =>
    rw [r.grow]
    have q : g n x < t := lt_of_not_ge fun a => not_le.mpr (show n < hit g t x by omega)
      (r.here.first.mpr a)
    exact add_le_add q.le le_rfl

theorem price (pt : 0 ≤ t) {B : Set (Path A)} (mb : MeasurableSet B) :
    p.μ.real {x | shift (e (hit g t x)) x ∈ B} ≤ ∫ x in B, 1 + w x / a ∂p.μ := by
  let s := Finset.range (⌈t/a⌉₊ + 1)
  let F := fun i => B ∩ {y | h i y ∈ Icc t (t+w y)}
  have m (i) : MeasurableSet (F i) :=
    mb.inter ((measurableSet_le measurable_const (r.away.meas i)).inter
      (measurableSet_le (r.away.meas i) (measurable_const.add r.meas)))
  have sub : {x | shift (e (hit g t x)) x ∈ B} ⊆ ⋃ i ∈ s, shift (e i) ⁻¹' F i := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨hit g t x,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (r.here.cap _ _)),hx,?_⟩
    change h (hit g t x) (shift (e (hit g t x)) x) ∈ Icc t (t+w (shift (e (hit g t x)) x))
    rw [r.undo]
    exact r.end_range pt x
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s _).trans ?_)
  simp_rw [fun i => (r.move i).measureReal_preimage (m i).nullMeasurableSet]
  rw [←integral_indicator mb]
  apply count_cost s (fun i _ => m i) (((integrable_const (1:ℝ)).add
    (r.cost.div_const a)).indicator mb)
  intro y
  letI : DecidablePred (fun i => y ∈ F i) := fun _ => Classical.propDecidable _
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]
    exact r.away.count (r.nn _) fun i hi => (Finset.mem_filter.mp hi).2.2
  have neg (i) (_hi : i ∈ s) : y ∉ F i := fun z => hy z.1
  rw [Set.indicator_of_notMem hy,Finset.filter_false_of_mem neg,Finset.card_empty,Nat.cast_zero]

end Facing

end Flight

end CutOverlaps.History.Junction
end

/-! First moments suffice for every truncation at a crossing.
In particular the overshoot itself need not be integrable. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable {e : ℕ → ℤ} {w : Path A → ℝ} {ε : ℝ}

omit [MeasurableSpace A] in
theorem truncation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (mf : Measurable f) (i : Integrable f μ) :
    Tendsto (fun b => ∫ x in {x | b < f x}, f x ∂μ) atTop (𝓝 0) := by
  let F := fun b => {x | b < f x}.indicator f
  have m (b : ℝ) : MeasurableSet {x | b < f x} := measurableSet_lt measurable_const mf
  have l : ∀ᵐ x ∂μ, Tendsto (fun b => F b x) atTop (𝓝 0) := by
    filter_upwards with x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (f x)] with b hb
    exact Set.indicator_of_notMem (show x ∉ {x | b < f x} from not_lt.mpr hb) f
  have t := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ => (0:ℝ)) (fun x => ‖f x‖) (Eventually.of_forall fun b =>
      (mf.indicator (m b)).aestronglyMeasurable) (Eventually.of_forall fun b =>
        ae_of_all _ fun x => norm_indicator_le_norm_self _ _) i.norm l
  rw [integral_zero] at t
  exact t.congr fun b => integral_indicator (m _)

omit [MeasurableSpace A] in
theorem small_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (mf : Measurable f) (i : Integrable f μ) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B, MeasurableSet B → μ.real B ≤ δ → (∫ x in B, f x ∂μ) ≤ ε := by
  obtain ⟨b,l,pb⟩ := (((truncation mf i).eventually_lt_const
    (half_pos pe)).and (eventually_gt_atTop (0:ℝ))).exists
  let H := {x | b < f x}
  have m : MeasurableSet H := measurableSet_lt measurable_const mf
  refine ⟨ε/2/b,div_pos (half_pos pe) pb,fun B mb small => ?_⟩
  rw [←integral_indicator mb]
  have ib := (integrable_const (μ := μ) b).indicator mb
  refine (integral_mono (i.indicator mb) (ib.add (i.indicator m)) ?_).trans ?_
  · intro x
    by_cases e : b < f x <;> by_cases z : x ∈ B <;>
      simp [H,e,z] <;> linarith
  simp only [Pi.add_apply]
  rw [integral_add ib (i.indicator m),integral_indicator m,integral_indicator mb,
    setIntegral_const,smul_eq_mul]
  linarith only [l,(le_div_iff₀ pb).mp small]

theorem Facing.uniform (r : Facing p a g h e w) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B, MeasurableSet B → p.μ.real B ≤ δ →
      ∀ t : ℝ, 0 ≤ t → p.μ.real {x | shift (e (hit g t x)) x ∈ B} ≤ ε := by
  obtain ⟨δ,u,y⟩ := small_integral (measurable_const.add (r.meas.div_const a))
    ((integrable_const (1:ℝ)).add (r.cost.div_const a)) pe
  exact ⟨δ,u,fun B mb l _ ht => (r.price ht mb).trans (y B mb l)⟩

end Flight

end CutOverlaps.History.Junction
end

/-! Forward and backward sums of log contraction over the same
underlying two-sided process, with natural logarithms throughout. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [Countable A] [MeasurableSingletonClass A]

def spanCost (S : Similarities A E) (v : List A) := -Real.log (Trip.factor S.ρ v)

def front (S : Similarities A E) (n : ℕ) (x : Path A) := spanCost S (chunk n x)

def rear (S : Similarities A E) (n : ℕ) (x : Path A) := front S n (shift (-(n:ℤ)) x)

theorem front_m (S : Similarities A E) (n : ℕ) : Measurable (front S n) :=
  fun T _ => chunk_m n (fun v => spanCost S v ∈ T)

theorem rear_m (S : Similarities A E) (n : ℕ) : Measurable (rear S n) :=
  (front_m S n).comp (measurable_shift _)

omit [Countable A] [MeasurableSingletonClass A] in
theorem span_add (S : Similarities A E) (u v : List A) :
    spanCost S (u ++ v) = spanCost S u + spanCost S v := by
  rw [spanCost,S.factor_append,Real.log_mul (Trip.factor_pos S.pos _).ne'
    (Trip.factor_pos S.pos _).ne',neg_add]
  rfl

omit [Countable A] [MeasurableSingletonClass A] in
theorem front_add (S : Similarities A E) (i j : ℕ) (x : Path A) :
    front S (i+j) x = front S i x + front S j (shift i x) := by
  simp only [front,chunk_add,span_add]

omit [Countable A] [MeasurableSingletonClass A] in
theorem rear_add (S : Similarities A E) (i j : ℕ) (x : Path A) :
    rear S (i+j) x = rear S i x + rear S j (shift (-(i:ℤ)) x) := by
  rw [Nat.add_comm, rear,front_add,add_at,Nat.cast_add,
    show -((j:ℤ)+i)+j= -i by omega,add_comm]
  simp only [rear,add_at,show -((j:ℤ)+i)= -i + -j by omega]

omit [Countable A] [MeasurableSingletonClass A] in
theorem front_one (S : Similarities A E) (x : Path A) : front S 1 x = S.loss x := by
  simp [front,spanCost,chunk_one,Trip.factor,loss]

omit [Countable A] [MeasurableSingletonClass A] in
theorem rear_one (S : Similarities A E) (x : Path A) :
    rear S 1 x = S.loss (shift (-1) x) := by simp [rear,front_one]

theorem ladders (pa : 0 < a) (base : ∀ i, a ≤ -Real.log (S.ρ i)) :
    Ladder (front S) a ∧ Ladder (rear S) a := by
  refine ⟨⟨pa,front_m S,fun x => ?_,fun n x => ?_⟩,⟨pa,rear_m S,fun x => ?_,fun n x => ?_⟩⟩
  · simp [front,spanCost,chunk,Trip.factor]
  · rw [front_add,front_one]
    exact add_le_add le_rfl (base _)
  · simp [rear,front,spanCost,chunk,Trip.factor]
  rw [rear_add,rear_one]
  exact add_le_add le_rfl (base _)

end Flight

end CutOverlaps.History.Junction
end

/-! The two reindexing bounds and tight overshoots from the
integrable spelling hypothesis on the actual system. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [Countable A] [MeasurableSingletonClass A]

def Outbound (p : Law A) (S : Similarities A E) (a : ℝ) :=
  Facing p a (front S) (rear S) (fun i => (i:ℤ)) (fun x => S.loss (shift (-1) x))

def Inbound (p : Law A) (S : Similarities A E) (a : ℝ) :=
  Facing p a (rear S) (front S) (fun i => -(i:ℤ)) S.loss

theorem crossings (d : IntegrableWords p S) :
    ∃ a, Outbound p S a ∧ Inbound p S a := by
  obtain ⟨a,pa,base⟩ := d.loss_floor
  obtain ⟨f,r⟩ := ladders pa base
  have pm : MeasurePreserving (shift (-1)) p.μ p.μ := by simpa using p.moves_back 1
  refine ⟨a,⟨f,r,p.moves,?_,?_,fun _ => (S.loss_pos _).le,
    S.loss_m.comp (measurable_shift _),pm.integrable_comp_of_integrable d.clock⟩,
    ⟨r,f,p.moves_back,fun _ _ => rfl,?_,fun _ => (S.loss_pos _).le,S.loss_m,d.clock⟩⟩
  · intro i x
    simp only [rear,back]
  · intro i x
    rw [front_add,front_one,add_at,Nat.cast_add,Nat.cast_one,add_neg_cancel_right]
  intro i x
  rw [rear_add,rear_one,add_at,Nat.cast_add,Nat.cast_one,neg_add_rev,add_comm (-1)]

omit [Countable A] [MeasurableSingletonClass A] in
theorem Facing.tight {e : ℕ → ℤ} {w : Path A → ℝ} {ε : ℝ}
    (r : Facing p a g h e w) (pe : 0 < ε) :
    ∀ᶠ B in atTop, ∀ t : ℝ, 0 ≤ t →
      p.μ.real {x | t+B < g (hit g t x) x} ≤ ε := by
  obtain ⟨δ,pd,h⟩ := r.uniform pe
  have l := Clock.eventually_full (μ := p.μ) (G := fun B => {x | w x ≤ B})
    (fun _ => measurableSet_le r.meas measurable_const)
    (ae_of_all _ fun x => eventually_ge_atTop (w x))
  filter_upwards [l.eventually_lt_const pd] with B hb t ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h _ (measurableSet_le r.meas measurable_const).compl hb.le t ht)
  intro x hx
  exact not_le.mpr ((add_lt_add_iff_left _).mp (lt_of_lt_of_le hx (r.end_range ht x).2))

end Flight

end CutOverlaps.History.Junction
end

/-! The law after a stopping time given the complete past at
its end. Remixing works both unconditionally and in almost every past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
open Clock

structure Trial (A : Type*) [MeasurableSpace A] where
  N : Path A → ℕ
  meas : Measurable N
  known : ∀ n x y, atCut n x = atCut n y → N x = n → N y = n

namespace Trial
variable (T : Trial A)

def rows (p : Law A) : ProbabilityTheory.Kernel (Path A) (Path A) where
  toFun x := (now p (T.N x)).row x
  measurable' := select_m (f := fun n => ⇑(now p n).row) T.meas (fun n => ((now p n).row).measurable)

instance (p : Law A) : IsMarkovKernel (T.rows p) where
  isProbabilityMeasure x := show IsProbabilityMeasure ((now p (T.N x)).row x) by infer_instance

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
def last (x : Path A) := atCut (T.N x) x

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem last_m : Measurable T.last := select_m (f := atCut) T.meas Clock.measurable

theorem row (p : Law A) (x : Path A) :
    T.rows p x = (p.fresh (T.last x)).map (shift (-(T.N x:ℤ))) :=
  Clock.row p (T.N x) x

theorem mixes {μ : Measure (Path A)}
    (b : ∀ n, (now p n).row ∘ₘ μ = μ)
    (k : ∀ n, ∀ᵐ x ∂μ, ∀ᵐ y ∂(now p n).row x, atCut n y = atCut n x) :
    T.rows p ∘ₘ μ = μ := by
  ext B m
  let F := fun i => {x | T.N x = i} ∩ B
  have mf (i) : MeasurableSet (F i) := (T.meas (measurableSet_singleton i)).inter m
  have e : (⋃ i, F i) = B := by
    ext x
    exact ⟨fun h => by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hi.2,
      fun h => mem_iUnion.mpr ⟨T.N x,rfl,h⟩⟩
  have dis : Pairwise (Function.onFun Disjoint F) :=
    fun _ _ l => disjoint_left.mpr fun _ h g => l (h.1.symm.trans g.1)
  have z : μ B = ∑' i, ∫⁻ x, (now p i).row x (F i) ∂μ := by
    calc
      μ B = μ (⋃ i, F i) := congrArg _ e.symm
      _ = _ := by
        rw [measure_iUnion dis mf]
        refine tsum_congr fun i => ?_
        exact congrArg (fun ν : Measure (Path A) => ν (F i)) (b i).symm |>.trans
          (Measure.bind_apply (mf _) (Kernel.aemeasurable _))

  rw [z,Measure.bind_apply m (Kernel.aemeasurable _),
    ←lintegral_tsum (fun i => ((now p i).row.measurable_coe (mf i)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr k] with x hx
  rw [tsum_eq_single (T.N x)]
  · change (now p (T.N x)).row x B = _
    apply measure_congr
    filter_upwards [hx (T.N x)] with y hy
    exact propext ⟨fun a => ⟨T.known _ _ _ hy.symm rfl,a⟩,fun a => a.2⟩
  intro i h
  suffices z : ∀ᵐ y ∂(now p i).row x, y ∉ F i by simpa using (ae_iff.mp z)
  filter_upwards [hx i] with y hy e
  exact h (T.known _ _ _ hy e.1).symm

end Trial

end Flight

end CutOverlaps.History.Junction
end

/-! The two laws of total probability at a stopping time and
simultaneous recovery of its observed prefix. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
open Clock

namespace Trial

variable (T : Trial A) {z : Stream A}

theorem total (p : Law A) : T.rows p ∘ₘ p.μ = p.μ := by
  refine T.mixes ?_ (fun n => (now p n).fibre)
  intro n
  ext B m
  have a := (now p n).total ((measurable_const (a := (1:ℝ≥0∞))).indicator m)
  rw [Measure.bind_apply m (Kernel.aemeasurable _)]
  simpa only [lintegral_indicator m,setLIntegral_const,one_mul] using a

theorem conditional (h : Regular p z) : T.rows p ∘ₘ p.fresh z = p.fresh z :=
  T.mixes h.stable h.knows

theorem reads (p : Law A) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂T.rows p x, chunk (T.N x) y = chunk (T.N x) x := by
  filter_upwards [ae_all_iff.mpr fun n => (now p n).fibre] with x hx
  change ∀ᵐ y ∂(now p (T.N x)).row x, _
  filter_upwards [hx (T.N x)] with y hy
  exact ((equals _ _ _).mp hy).2

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem outer (p : Law A) {P : Stream A → Prop} (h : ∀ᵐ z ∂p.pasts, P z) :
    ∀ᵐ x ∂p.μ, P (T.last x) := by
  filter_upwards [ae_all_iff.mpr fun n => (moves p n).quasiMeasurePreserving.ae h] with x hx
  exact hx (T.N x)

end Trial

end Flight

end CutOverlaps.History.Junction
end

/-! At a fixed number of letters past the first crossing, the
whole recentered past still has uniform absolute continuity. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [Countable A] [MeasurableSingletonClass A]

variable {ε : ℝ}
open Clock

omit [Countable A] [MeasurableSingletonClass A] in
theorem hit_agree (q : Ladder (front S) a)
    (eq : atCut n x = atCut n y) (l : hit (front S) t x ≤ n) :
    hit (front S) t x = hit (front S) t y := by
  have h (i) (hi : i ≤ n) : front S i x = front S i y :=
    congrArg (spanCost S) ((equals _ _ _).mp (earlier hi eq)).2
  have yx : hit (front S) t y ≤ hit (front S) t x :=
    q.first.mpr ((q.reaches _ _).trans_eq (h _ l))
  exact le_antisymm (q.first.mpr ((q.reaches _ _).trans_eq (h _ (yx.trans l)).symm)) yx

def pass (q : Ladder (front S) a) (t : ℝ) (j : ℕ) : Trial A where
  N x := hit (front S) t x + j
  meas := (q.hit_m _).add measurable_const
  known n x y e l := by
    rw [←hit_agree q e (show hit (front S) t x ≤ n by omega),l]

omit [Countable A] [MeasurableSingletonClass A] in
theorem pass_lower (q : Ladder (front S) a) (t : ℝ) (j : ℕ) (x : Path A) :
    t ≤ front S ((pass q t j).N x) x :=
  q.first.mp (Nat.le_add_right _ j)

omit [Countable A] [MeasurableSingletonClass A] in
theorem pass_past (r : Outbound p S a) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set (Stream A), MeasurableSet B → p.pasts.real B ≤ δ →
      ∀ t : ℝ, 0 ≤ t → ∀ j, p.μ.real {x | (pass r.here t j).last x ∈ B} ≤ ε := by
  obtain ⟨δ,pd,h⟩ := r.uniform pe
  refine ⟨δ,pd,fun B mB l t pt j => ?_⟩
  specialize h (atCut j ⁻¹' B) (Clock.measurable _ mB)
    (((moves p j).measureReal_preimage mB.nullMeasurableSet).trans_le l) t pt
  simpa only [pass,Trial.last,mem_preimage,atCut,add_at,Nat.cast_add] using h

end Flight

end CutOverlaps.History.Junction
end

/-! No integrability of the overshoot is used, even at a delayed
crossing. A uniformly small exceptional probability suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [Countable A] [MeasurableSingletonClass A]

variable {ε : ℝ}
open Clock

theorem pass_tight (r : Outbound p S a) (j : ℕ) (pe : 0 < ε) :
    ∀ᶠ B in atTop, ∀ t : ℝ, 0 ≤ t →
      p.μ.real {x | t+B < front S ((pass r.here t j).N x) x} ≤ ε := by
  obtain ⟨δ,pd,h⟩ := r.uniform pe
  let R := fun x => S.loss (shift (-1) x) + front S j x
  have m : Measurable R := r.meas.add (front_m _ _)
  have l := Clock.eventually_full (μ := p.μ) (G := fun B => {x | R x ≤ B})
    (fun _ => measurableSet_le m measurable_const)
    (ae_of_all _ fun x => eventually_ge_atTop (R x))
  filter_upwards [l.eventually_lt_const pd] with B hb t ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h _ (measurableSet_le m measurable_const).compl hb.le t ht)
  intro x hx
  let k := hit (front S) t x
  change t+B < front S (k+j) x at hx
  rw [front_add] at hx
  have l : front S k x ≤ t + S.loss (shift (-1) (shift k x)) := (r.end_range ht x).2
  change ¬ R (shift k x) ≤ B
  unfold R
  linarith only [l,hx]

end Flight

end CutOverlaps.History.Junction
end

/-! A forecast on the coarse cells. An arbitrary set of fine
labels is enough to compare all the discrete conditional laws. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

def nest (X : Report Ω I) (Y : Report Ω J) :=
  ∀ x y, X x = X y → Y x = Y y

def lift (X : Report Ω I) (Y : Report Ω J) (z : J) (i : I) : J :=
  if h : ∃ x, X x = i then Y h.choose else z

omit [Countable I] [Countable J] in
theorem lifted (h : nest X Y) (z : J) (x : Ω) : lift X Y z (X x) = Y x := by
  have e : ∃ y, X y = X x := ⟨_,rfl⟩
  exact (dif_pos e).trans (h _ x e.choose_spec)

def expect (μ : Measure Ω) (Y : Report Ω J) (B : Set Ω) (j : J) :=
  μ.real (Y.fibre j ∩ B) / mass μ Y j

omit [Countable J] in
theorem values (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Report Ω J) (B : Set Ω)
    (j : J) : expect μ Y B j ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg measureReal_nonneg (nn _ _ _),?_⟩
  rcases (nn μ Y j).eq_or_lt with e|l
  · simp [expect,←e]
  exact (div_le_one l).mpr (measureReal_mono inter_subset_left)

theorem bounded {f : J → ℝ} (h : ∀ j, f j ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => f (Y x)) ν :=
  (integrable_const (1:ℝ)).mono_nonneg (Y.measurable _).aestronglyMeasurable
    (ae_of_all _ fun _ => (h _).1) (ae_of_all _ fun _ => (h _).2)

theorem weight (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Y : Report Ω J) : Integrable (fun x => mass ν Y (Y x) / mass μ Y (Y x)) μ :=
  (ratio_estimate μ Y (nn ν Y) (total ν Y).summable 1 (total ν Y).tsum_eq.le).1

theorem forecast_eq (Y : Report Ω J) {B : Set Ω} (m : MeasurableSet B) :
    (∫ x in B, mass ν Y (Y x) / mass μ Y (Y x) ∂μ) =
      ∫ x, expect μ Y B (Y x) ∂ν := by
  let f := fun x => mass ν Y (Y x) / mass μ Y (Y x)
  have i : Integrable (B.indicator f) μ := (weight μ ν Y).indicator m
  have e := hasSum_integral_iUnion Y.fibre_m Y.separate i.integrableOn
  rw [Y.cover,setIntegral_univ,integral_indicator m] at e
  refine e.unique ?_
  convert Y.sum (μ := ν) (g := expect μ Y B) (bounded (ν := ν) (Y := Y) (values μ Y B)) using 1
  funext j
  rw [integral_indicator m,Measure.restrict_restrict m,inter_comm]
  have same : (∫ x in Y.fibre j ∩ B, f x ∂μ) =
      ∫ _ in Y.fibre j ∩ B, mass ν Y j / mass μ Y j ∂μ :=
    setIntegral_congr_fun ((Y.row j).inter m) fun _ hx => by
      unfold f
      rw [show Y _ = j from hx.1]
  rw [same,setIntegral_const,smul_eq_mul,expect]
  ring

end Forecast

end CutOverlaps.History.Junction
end

/-! Under the empirical row, a likelihood weighted by any
nonnegative fine event costs at most the common forecast. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

def odds (μ ν : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (x : Ω) :=
  mass μ X (X x) * (mass ν Y (Y x) / mass μ Y (Y x)) / mass ν X (X x)

omit [Countable J] [Countable I] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem odds_nn (x : Ω) : 0 ≤ odds μ ν X Y x :=
  div_nonneg (mul_nonneg (nn _ _ _) (div_nonneg (nn _ _ _) (nn _ _ _))) (nn _ _ _)

theorem weighted (h : nest X Y) (B : Set I) :
    Integrable ((X ⁻¹' B).indicator (odds μ ν X Y)) ν ∧
    (∫ x in X ⁻¹' B, odds μ ν X Y x ∂ν) ≤
       ∫ x, expect μ Y (X ⁻¹' B) (Y x) ∂ν := by
  let A := X ⁻¹' B
  have m : MeasurableSet A := X.observe (· ∈ B)
  obtain ⟨x₀,_⟩ := (ae_of_all ν fun _ => True.intro).exists
  let z := Y x₀
  let g := B.indicator (fun i => mass ν Y (lift X Y z i) / mass μ Y (lift X Y z i))
  let q := fun i => mass μ X i * g i
  have e : (fun x => g (X x)) =
      A.indicator (fun x => mass ν Y (Y x) / mass μ Y (Y x)) := by
    funext x
    simp only [g,Set.indicator,lifted h,A,mem_preimage]
  have nq (i) : 0 ≤ q i := mul_nonneg (nn _ _ _) (Set.indicator_nonneg (fun _ _ =>
    div_nonneg (nn _ _ _) (nn _ _ _)) _)
  have ig : Integrable (fun x => g (X x)) μ := e.symm ▸ (weight μ ν Y).indicator m
  have s : HasSum q _ := X.sum (g := g) ig
  rw [e,integral_indicator m] at s
  rw [←integral_indicator m,←forecast_eq Y m]
  have eq : (A.indicator (odds μ ν X Y)) = ratio ν X q := by
    funext x
    by_cases a : X x ∈ B <;> simp [g,Set.indicator,odds,lifted h,A,ratio,q,a]
  rw [eq]
  exact ratio_estimate ν X nq s.summable _ s.tsum_eq.le

theorem limit (h : nest X Y) :
    Integrable (odds μ ν X Y) ν ∧ (∫ x, odds μ ν X Y x ∂ν) ≤ 1 := by
  have l := weighted (μ := μ) (ν := ν) h univ
  rw [preimage_univ,indicator_univ,setIntegral_univ] at l
  refine ⟨l.1,l.2.trans ?_⟩
  simpa using integral_mono (bounded (ν := ν) (Y := Y) (values μ Y univ))
    (integrable_const (1:ℝ)) (fun x => (values μ Y univ (Y x)).2)

end Forecast

end CutOverlaps.History.Junction
end
