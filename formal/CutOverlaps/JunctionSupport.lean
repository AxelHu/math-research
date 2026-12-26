import CutOverlaps.JunctionCodings
import CutOverlaps.JunctionVisible
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing

/-! Conditional positivity of every finite word whose edge labels agree with a given state path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
variable {A : Type*} {b : ℕ} [NeZero b]

def places0 (m : ℕ) (k : Fin m) := (k.val : ℤ)

theorem starts (m : ℕ) (x : Stream (Fin b)) :
    0 < Ribbon.iid b {z | ∀ k < m, z (k:ℤ) = x k} := by
  let s := places0 m
  have hs : Function.Injective s := by
    intro a c e
    unfold s places0 at e
    ext
    omega
  let v := (Ribbon.code b m) (fun k => x k)
  have h := Ribbon.flat (b := b) _ hs
  have pos : 0 < Ribbon.iid b ((Ribbon.read s) ⁻¹' {v}) := by
    rw [h.measure_preimage (measurableSet_singleton _).nullMeasurableSet,Digit.single]
    exact ENNReal.div_pos one_ne_zero (by finiteness)
  refine pos.trans_le (measure_mono ?_)
  intro z hz k hk
  have e : z ∘ s = fun j : Fin m => x j := (Ribbon.code b m).injective hz
  exact congrFun e ⟨k,hk⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem colored_word {u : ℕ → ℕ → A} {x : Path ℕ} {r : ℕ → ℕ} {W : Set Spot}
    (sep : Separated r W) (m : ℕ) (a : Stream (SymbolPair A b))
    (tags : ∀ k < m, u (x k) (x (k+1)) = (a k).1) :
    0 < Ink.law r b {z | Junction.future (mark u x (paint W z)) ∈ front a m} := by
  let E := {z : Tracks b | Junction.future (mark u x z) ∈ front a m}
  have mE : MeasurableSet E := (future_m.comp
    (mark_m u measurable_const measurable_id)) (front_m a m)
  have rawPos : 0 < raw b E := by
    let left := fun k => (a k).2.1
    let right := fun k => (a k).2.2
    have l := starts m left
    have s := starts m right
    have both := ENNReal.mul_pos l.ne' s.ne'
    rw [←Measure.prod_prod] at both
    refine both.trans_le (measure_mono ?_)
    intro z hz k hk
    rw [future_at]
    exact Prod.ext (tags k hk) (Prod.ext (hz.1 k hk) (hz.2 k hk))
  let D := Finset.univ.image (places0 m)
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator mE
  have keep : ∀ y z : Tracks b, (∀ k ∈ D, y.1 k = z.1 k ∧ y.2 k = z.2 k) → f y = f z := by
    intro y z h
    have e (k : ℕ) (hk : k < m) : Junction.future (mark u x y) k =
        Junction.future (mark u x z) k := by
      obtain ⟨l,r⟩ := h k (Finset.mem_image.mpr ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩)
      rw [future_at,future_at]
      exact Prod.ext rfl (Prod.ext l r)
    have same : y ∈ E ↔ z ∈ E := by
      constructor
      · intro a k hk
        exact (e k hk).symm.trans (a k hk)
      intro a k hk
      exact (e k hk).trans (a k hk)
    by_cases hy : y ∈ E
    · rw [show f y = 1 from indicator_of_mem hy _,show f z = 1 from indicator_of_mem (same.mp hy) _]
    rw [show f y = 0 from indicator_of_notMem hy _,
      show f z = 0 from indicator_of_notMem (mt same.mpr hy) _]
  have pos : 0 < ∫⁻ z, f z ∂raw b := by
    unfold f
    rw [lintegral_indicator mE,setLIntegral_const,one_mul]
    exact rawPos
  have hp := window_positive sep D mf keep pos
  rw [←lintegral_map mf (paint_m sep)] at hp
  unfold f at hp
  rw [lintegral_indicator mE,setLIntegral_const,one_mul,Measure.map_apply (paint_m sep) mE] at hp
  exact hp

end CutOverlaps.History.Tail
end

/-! Every permitted finite label path can be followed with positive probability from each state. Filling in arbitrary digit pairs gives full support of every visible half-law and hence of the unconditioned process. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

omit [NeZero b] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem spelling (a : Stream A) :
    ∃ y : Stream ℕ, ∀ k, 0 < w.chain.P (push i y k) (y k) ∧ d.label (push i y k) (y k) = a k := by
  choose next ok using d.realize
  let path : ℕ → ℕ := Nat.rec i (fun k j => next j (a k))
  refine ⟨(fun k => path (k+1)),fun k => ?_⟩
  have e : push i (fun k => path (k+1)) k = path k := by cases k <;> rfl
  rw [e]
  exact ⟨(w.jump_edge _ _).mpr (ok (path k) (a k)).1,(ok (path k) (a k)).2⟩

theorem full_piece (a : Stream (SymbolPair A b)) (m : ℕ) :
    0 < (w.piece d i).joint.snd (front a m) := by
  obtain ⟨y,hy⟩ := w.spelling d i (fun k => (a k).1)
  have h : 0 < w.chain.both i (univ ×ˢ front y m) := by
    rw [Chain.both,Measure.prod_prod,measure_univ,one_mul]
    exact w.chain.possible i y m (fun k _ => (hy k).1)
  have g : MeasurePreserving (fun z => Junction.future (t.output n d.label (t.pin n i z)))
      (w.supply i) (w.piece d i).joint.snd :=
    (show MeasurePreserving Prod.snd (w.piece d i).joint (w.piece d i).joint.snd
      from ⟨measurable_snd,rfl⟩).comp (w.joint_piece d i)
  rw [←g.measure_preimage (front_m _ _).nullMeasurableSet]
  refine pos_iff_ne_zero.mpr fun zero => ?_
  have bad : ∀ᵐ z ∂w.supply i, Junction.future (t.output n d.label (t.pin n i z)) ∉ front a m :=
    ae_iff.mpr (by simpa only [not_not] using zero)
  rw [supply] at bad
  obtain ⟨z,hz,rare⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod bad))
  have tags (k : ℕ) (hk : k < m) :
      d.label (stitch i z k) (stitch i z (k+1)) = (a k).1 := by
    have v : stitch i z k = push i y k := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.cast_succ,stitch_plus]
        exact hz.2 k (Nat.lt_of_succ_lt hk)
    rw [v,stitch_plus,hz.2 k hk]
    exact (hy k).2
  have pos := colored_word (t.separated n (stitch i z)) m a tags
  exact pos.ne' (by simpa only [not_not] using ae_iff.mp rare)

theorem full_observation (a : Stream (SymbolPair A b)) (m : ℕ) :
    0 < (w.process d).μ (Junction.future ⁻¹' front a m) := by
  have sub : (w.piece d 0).joint ≪ (w.mixture d).p :=
    dominated (p := w.π) (i := 0) (fun j => (w.piece d j).joint) (w.chain.pos 0)
  have h : 0 < (w.mixture d).p (Prod.snd ⁻¹' front a m) := by
    refine pos_iff_ne_zero.mpr fun e => (w.full_piece d 0 a m).ne' ?_
    rw [Measure.snd,Measure.map_apply measurable_snd (front_m _ _)]
    exact sub e
  rw [←w.process_pair d,Junction.Law.pair,
    Measure.map_apply (CommonStates.Process.m_cut _) (measurable_snd (front_m _ _))] at h
  exact h

end Weights

end CutOverlaps.History.Tail
end

/-! Enumerate the first occurrence of each value of a sequence with infinite range. Earlier representatives remain earlier after deleting repetitions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace First
variable {G : Type*} (f : ℕ → G)

def first (i : ℕ) := ∀ j, f j = f i → i ≤ j

theorem zero : first f 0 := fun _ _ => Nat.zero_le _

theorem before (i : ℕ) : ∃ j, first f j ∧ j ≤ i ∧ f j = f i := by
  have a : ∃ j, f j = f i := ⟨i,rfl⟩
  have h := Nat.find_spec a
  exact ⟨Nat.find a,fun j e => Nat.find_min' a (e.trans h),Nat.find_min' a rfl,h⟩

variable {f} (h : (range f).Infinite)

theorem many (h : (range f).Infinite) : (setOf (first f)).Infinite := by
  have sub : range f ⊆ f '' setOf (first f) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,_,e⟩ := before f i
    exact ⟨j,hj,e⟩
  exact fun fin => h ((fin.image f).subset sub)

def visit (f : ℕ → G) := f ∘ Nat.nth (first f)

include h

theorem prior (i : ℕ) : ∃ j, Nat.nth (first f) j ≤ i ∧ visit f j = f i := by
  obtain ⟨k,hk,ki,e⟩ := before f i
  have old : k ∈ range (Nat.nth (first f)) := by
    rw [Nat.range_nth_of_infinite (many h)]
    exact hk
  obtain ⟨j,rfl⟩ := old
  exact ⟨j,ki,e⟩

theorem same : range (visit f) = range f := by
  refine Set.Subset.antisymm (range_comp_subset_range _ _) ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,_,e⟩ := prior h i
  exact ⟨j,e⟩

theorem injective : Function.Injective (visit f) := by
  intro i j e
  have a := Nat.nth_mem_of_infinite (many h) i
  have b := Nat.nth_mem_of_infinite (many h) j
  exact (Nat.nth_strictMono (many h)).injective (le_antisymm (a _ e.symm) (b _ e))

omit h in
theorem init (f : ℕ → G) : visit f 0 = f 0 := by
  have e : sInf (setOf (first f)) = 0 := Nat.eq_zero_of_le_zero
    (csInf_le (OrderBot.bddBelow _) (zero f))
  rw [visit,Function.comp_apply,Nat.nth_zero,e]

end First

end CutOverlaps.History.Tail
end

/-! A finite symmetric set generates its countably infinite group via pair-recursive words. Since every nonzero code uses a smaller parent code, first occurrences yield a connected enumeration. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Generators (A G : Type*) [Group G] where
  step : A → G
  injective : Function.Injective step
  idle : 1 ∈ range step
  inverse : ∀ a, (step a)⁻¹ ∈ range step
  infinite : (↑(Subgroup.closure (range step)) : Set G).Infinite

namespace Generators
variable {A G : Type*} [Group G] [Finite A] [Nonempty A] (s : Generators A G)

def letters (A : Type*) [Finite A] [Nonempty A] := (exists_surjective_nat A).choose
theorem onto : Function.Surjective (letters A) := (exists_surjective_nat A).choose_spec

def word : ℕ → G
  | 0 => 1
  | k+1 => s.step (letters A k.unpair.1) * word k.unpair.2
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le k)

theorem expand {x : G} (hx : x ∈ range s.step) {y : G} (hy : y ∈ range s.word) :
    x*y ∈ range s.word := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨i,rfl⟩ := onto a
  exact ⟨Nat.pair i j + 1,by rw [word,Nat.unpair_pair]⟩

theorem produced (k : ℕ) : s.word k ∈ Subgroup.closure (range s.step) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [word]; exact one_mem _
    | succ k =>
      rw [word]
      exact mul_mem (Subgroup.subset_closure (mem_range_self _))
        (ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le k)))

theorem all_words : range s.word = ↑(Subgroup.closure (range s.step)) := by
  refine Set.Subset.antisymm (range_subset_iff.mpr s.produced) ?_
  intro x hx
  change x ∈ Subgroup.closure (range s.step) at hx
  refine Subgroup.closure_induction_left (p := fun x _ => x ∈ range s.word)
    ⟨0,by rw [word]⟩ (fun _ hz _ _ hy => s.expand hz hy) ?_ hx
  rintro _ ⟨a,rfl⟩ y _ hy
  exact s.expand (s.inverse a) hy

theorem many : (range s.word).Infinite := by rw [s.all_words]; exact s.infinite

def state := First.visit s.word

theorem all_states : range s.state = ↑(Subgroup.closure (range s.step)) :=
  (First.same s.many).trans s.all_words

theorem unique : Function.Injective s.state := First.injective s.many

theorem root : s.state 0 = 1 := (First.init s.word).trans (by rw [word])

def edge (i j : ℕ) := s.state i * (s.state j)⁻¹ ∈ range s.step

theorem earlier (i : ℕ) : ∃ j, j ≤ i ∧ s.edge (i+1) j := by
  have mono := Nat.nth_strictMono (First.many s.many)
  have h : 0 < Nat.nth (First.first s.word) (i+1) :=
    (Nat.zero_le _).trans_lt (mono (Nat.succ_pos i))
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨j,lt,eq⟩ := First.prior s.many k.unpair.2
  have jj : j < i+1 := mono.lt_iff_lt.mp
    ((lt.trans (Nat.unpair_right_le k)).trans_lt (e.symm ▸ Nat.lt_succ_self k))
  refine ⟨j,Nat.le_of_lt_succ jj,letters A k.unpair.1,?_⟩
  have h₁ : s.state (i+1) = s.word (k+1) := congrArg s.word e
  rw [h₁,word,show s.state j = s.word k.unpair.2 from eq,mul_inv_cancel_right]

end Generators

end CutOverlaps.History.Tail
end

/-! Actual Cayley edges have finite degree. They supply the proper parent map and a legal encoding whose increments realize every letter from every vertex. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Generators
variable {A G : Type*} [Group G] [Finite A] [Nonempty A] (s : Generators A G)

theorem loop (i : ℕ) : s.edge i i := by rw [edge,mul_inv_cancel]; exact s.idle

theorem reverse : Symmetric s.edge := by
  intro i j h
  obtain ⟨a,ha⟩ := h
  have v := s.inverse a
  rw [ha,mul_inv_rev,inv_inv] at v
  exact v

def parent : ℕ → ℕ
  | 0 => 0
  | i+1 => (s.earlier i).choose

theorem linked (i : ℕ) : s.edge i (s.parent i) := by
  cases i with
  | zero => exact s.loop 0
  | succ i => exact (s.earlier i).choose_spec.2

theorem proper : Tendsto s.parent atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  let f : A × Fin k → G := fun z => s.step z.1 * s.state z.2.val
  have fin := (finite_range f).preimage (s.unique.injOn (s := s.state ⁻¹' range f))
  obtain ⟨M,hM⟩ := fin.bddAbove
  filter_upwards [eventually_gt_atTop M] with i hi
  by_contra! lt
  obtain ⟨a,ha⟩ := s.linked i
  apply hi.not_ge
  apply hM
  refine ⟨(a,⟨s.parent i,lt⟩),?_⟩
  simp only [f,ha,inv_mul_cancel_right]

def tree : Tree where
  edge := s.edge
  refl := s.loop
  symm := s.reverse
  up := s.parent
  root := rfl
  shorter i := (s.earlier i).choose_spec.1
  proper := s.proper
  attached := s.linked

def encoding : Encoding s.tree A G where
  state := s.state
  injective := s.unique
  label i j := Function.invFun s.step (s.state i * (s.state j)⁻¹)
  step := s.step
  legal _ _ h := Function.invFun_eq h
  realize i a := by
    have v : (s.step a)⁻¹ * s.state i ∈ range s.state := by
      have h := show s.state i ∈ range s.state from mem_range_self _
      rw [s.all_states] at h ⊢
      exact mul_mem (inv_mem (Subgroup.subset_closure (mem_range_self a))) h
    obtain ⟨j,e⟩ := v
    have k : s.state i * (s.state j)⁻¹ = s.step a := by rw [e]; group
    exact ⟨j,⟨a,k.symm⟩,by rw [k,Function.leftInverse_invFun s.injective]⟩

end Generators

end CutOverlaps.History.Tail
end

/-! Simultaneous sharp weak tails, all subcritical moments, and the prescribed Luxemburg limit, for stationary full-support examples over a single alphabet attached to any infinite finitely generated group. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
variable {A G : Type*} [MeasurableSpace A] {Φ : ℝ → ℝ}

def rn (μ : Measure (Path A)) (x : Path A) := (μ.rnDeriv (joint μ 0) x).toReal

structure Sharp (Φ : ℝ → ℝ) (p : ℕ → Junction.Law A) : Prop where
  positive : ∀ n a m, 0 < (p n).μ (Junction.future ⁻¹' front a m)
  critical : ∀ n,
    IsBoundedUnder (· ≤ ·) atTop (profile (joint (p n).μ 0) (rn (p n).μ)) ∧
    limsup (profile (joint (p n).μ 0) (rn (p n).μ)) atTop = 1/4
  weak_limit : Tendsto (fun n => weak (joint (p n).μ 0) (centered (rn (p n).μ)))
    atTop (𝓝 (1/4))
  moment : ∀ {u : ℝ}, 1 ≤ u → u < 2 →
    Tendsto (fun n => eLpNorm (fun x => rn (p n).μ x - 1)
      (ENNReal.ofReal u) (joint (p n).μ 0)) atTop (𝓝 0)
  modular : ∀ {ε : ℝ}, 0 < ε →
    Tendsto (fun n => average (joint (p n).μ 0) (rn (p n).μ) (fun x => Φ (x/ε))) atTop (𝓝 0)
  luxemburg : Tendsto (fun n => lux Φ (joint (p n).μ 0)
    (fun x => rn (p n).μ x - 1)) atTop (𝓝 0)

theorem Sharp.reindex {p : ℕ → Junction.Law A} (s : Sharp Φ p) {e : ℕ → ℕ}
    (h : Tendsto e atTop atTop) : Sharp Φ (p ∘ e) where
  positive n := s.positive (e n)
  critical n := s.critical (e n)
  weak_limit := s.weak_limit.comp h
  moment a b := (s.moment a b).comp h
  modular a := (s.modular a).comp h
  luxemburg := s.luxemburg.comp h

theorem Charges.conclusion {m : ℕ → Mixture (Stream A) (Stream A) ℕ} (c : Charges m Φ)
    (h : Young Φ) {p : ℕ → Junction.Law A} (e : ∀ n, (p n).μ = (m n).full)
    (positive : ∀ n a r, 0 < (p n).μ (Junction.future ⁻¹' front a r)) : Sharp Φ p where
  positive := positive
  critical n := by rw [e]; exact c.critical n
  weak_limit := by simp only [e]; exact c.weak_limit
  moment lo hi := by simp only [e]; exact c.moment lo hi
  modular he := by simp only [e]; exact c.modular h he
  luxemburg := by simp only [e]; exact c.luxemburg h

variable [Group G] [Finite A] [Nonempty A] [MeasurableSingletonClass A]
  {b : ℕ} [NeZero b] (s : Generators A G)

theorem Generators.sharp (h : Young Φ) (w : ∀ n, Weights s.tree n b Φ) :
    Sharp Φ (fun n => (w n).process s.encoding) :=
  (Sample.charges (m := fun n => (w n).mixture s.encoding)
    (fun n => (w n).sample s.encoding)).conclusion h
    (fun n => (w n).realize s.encoding) (fun n => (w n).full_observation s.encoding)

include s in
theorem Generators.series (h : Young Φ) (hb : 1 < b) :
    ∃ p : ℕ → Junction.Law (SymbolPair A b), Sharp Φ p := by
  let w := fun n => (s.tree.weights n hb h).some
  exact ⟨_,s.sharp h w⟩

end CutOverlaps.History.Tail
end

/-! Package the countable group with its unit translation axis. This exists in every real finite dimension at least two, on a fixed finite alphabet. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame (A E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    extends Generators A (O E) where
  axis : E
  unit : ‖axis‖ = 1
  dense : closure (op '' (Subgroup.closure (range step) : Set (O E))) = special E

variable [FiniteDimensional ℝ E]

theorem exists_frame (hd : 2 ≤ finrank ℝ E) : ∃ m : ℕ, 0 < m ∧ Nonempty (Frame (Fin m) E) := by
  let B := stdOrthonormalBasis ℝ E
  let i : Fin (finrank ℝ E) := ⟨0,by omega⟩
  let j : Fin (finrank ℝ E) := ⟨1,by omega⟩
  have ij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let C := moves B i
  letI : Fintype C := (moves_finite B i).fintype
  letI : Nonempty C := ⟨⟨1,moves_one B i⟩⟩
  let q := (Fintype.equivFin C).symm
  let f := fun a => (q a).val
  have eq : range f = C := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      exact (q a).property
    intro hg
    exact ⟨q.symm ⟨g,hg⟩,congrArg Subtype.val (q.apply_symm_apply ⟨g,hg⟩)⟩
  refine ⟨Fintype.card C,Fintype.card_pos,⟨{
    step := f
    injective := Subtype.val_injective.comp q.injective
    idle := by rw [eq]; exact moves_one _ _
    inverse := fun a => by rw [eq]; exact moves_inv _ _ (q a).property
    infinite := by rw [eq]; exact generated_infinite B i ij
    axis := B i
    unit := B.orthonormal.norm_eq_one _
    dense := by rw [eq]; exact generated B i
  }⟩⟩

namespace Frame
variable {A : Type*} (d : Frame A E)

theorem trivial (U : Submodule ℝ E) (h : ∀ a, ∀ x ∈ U, d.step a x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have incl (g : O E) (hg : g ∈ Subgroup.closure (range d.step)) :
      ∀ x ∈ U, g x ∈ U := by
    induction hg using Subgroup.closure_induction_left with
    | one => exact fun _ hx => hx
    | mul_left g hg k _ ih =>
      obtain ⟨a,rfl⟩ := hg
      exact fun x hx => h a _ (ih x hx)
    | inv_mul_cancel g hg k _ ih =>
      obtain ⟨a,rfl⟩ := hg
      obtain ⟨b,hb⟩ := d.inverse a
      rw [←hb]
      exact fun x hx => h b _ (ih x hx)
  apply irreducible
  intro g det x hx
  have closed : IsClosed {L : E →L[ℝ] E | L x ∈ U} :=
    U.closed_of_finiteDimensional.preimage (ContinuousLinearMap.apply ℝ E x).continuous
  have sub : op '' (Subgroup.closure (range d.step) : Set (O E)) ⊆ {L : E →L[ℝ] E | L x ∈ U} := by
    rintro _ ⟨k,hk,rfl⟩
    exact incl k hk x hx
  have all := closure_minimal sub closed
  rw [d.dense,special_image] at all
  exact all (show op g ∈ op '' {j : O E | orient j = 1} from ⟨g,det,rfl⟩)

end Frame

end Rotations

end CutOverlaps.History.Tail
end

/-! Scalar positional decoding for a rational similarity ratio. Multiplication by the denominator to the last index leaves exactly the final digit modulo that denominator. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Peel
variable {B n : ℕ}

def read (u : Fin n → Fin (B+1)) : ℝ :=
  ∑ i, ((B:ℝ) / (B+1))^i.val * (u i).val

theorem step (u : Fin (n+1) → Fin (B+1)) : read u =
    read (u ∘ Fin.castSucc) + ((B:ℝ) / (B+1))^n * (u (Fin.last n)).val :=
  Fin.sum_univ_castSucc _

theorem scale (u : Fin (n+1) → Fin (B+1)) :
    read u * ((B:ℝ)+1)^n = read (u ∘ Fin.castSucc) * ((B:ℝ)+1)^n +
      B^n * ((u (Fin.last n)).val:ℝ) := by
  rw [step,add_mul,mul_right_comm (_ ^ n) ((_ : ℕ) : ℝ) _,←mul_pow,div_mul_cancel₀ _ (by positivity)]

theorem whole (u : Fin n → Fin (B+1)) :
    ∃ m : ℕ, read u * ((B:ℝ)+1)^n = ↑((B+1)*m) := by
  induction n with
  | zero => exact ⟨0,by simp [read]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (u ∘ Fin.castSucc)
    refine ⟨(B+1)*m + B^n * (u (Fin.last n)).val,?_⟩
    rw [pow_succ,←mul_assoc,scale,hm]
    push_cast
    ring

theorem last (u v : Fin (n+1) → Fin (B+1)) (e : read u = read v) :
    u (Fin.last n) = v (Fin.last n) := by
  obtain ⟨j,hj⟩ := whole (u ∘ Fin.castSucc)
  obtain ⟨k,hk⟩ := whole (v ∘ Fin.castSucc)
  have p := congrArg (fun x => x * ((B:ℝ)+1)^n) e
  dsimp only at p
  rw [scale,scale,hj,hk] at p
  have q : (B+1)*j + B^n * (u (Fin.last n)).val =
      (B+1)*k + B^n * (v (Fin.last n)).val := by exact_mod_cast p
  have r := congrArg (fun m => m % (B+1)) q
  simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at r
  have c : Nat.Coprime (B+1) B := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have h := Nat.ModEq.cancel_left_of_coprime (c.pow_right n).gcd_eq_one r
  exact Fin.ext (h.eq_of_lt_of_lt (u _).isLt (v _).isLt)

theorem unique (_h : 0 < B) (u v : Fin n → Fin (B+1))
    (e : (∑ i, ((B:ℝ) / (B+1))^i.val * (u i).val) =
      ∑ i, ((B:ℝ) / (B+1))^i.val * (v i).val) : u = v := by
  change read u = read v at e
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have h := last u v e
    rw [step,step,h] at e
    have k := ih (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (add_right_cancel e)
    funext i
    exact Fin.lastCases h (fun j => congrFun k j) i

end Peel

end CutOverlaps.History.Tail
end

/-! The original maps on the pair alphabet use base b²+1 and ratio b²/(b²+1). One free track already provides arbitrarily more entropy than the exponent times the ambient dimension. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

def base (b : ℕ) := b*b+1
def ratio (b : ℕ) := ((b*b : ℕ):ℝ) / (base b : ℝ)
def exponent (b : ℕ) := -Real.log (ratio b)

def digit (z : Fin b × Fin b) := (finProdFinEquiv z).val + 1

theorem digit_pos (z : Fin b × Fin b) : 0 < digit z := Nat.succ_pos _
theorem digit_lt (z : Fin b × Fin b) : digit z < base b :=
  Nat.succ_lt_succ (finProdFinEquiv z).isLt
theorem digit_injective : Function.Injective (digit (b := b)) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext (Nat.succ.inj h))

theorem base_pos (b : ℕ) : 0 < base b := Nat.succ_pos _

variable [NeZero b]

theorem ratio_pos : 0 < ratio b := by
  have h := NeZero.pos b
  rw [ratio,base]
  positivity

omit [NeZero b] in
theorem ratio_small : ratio b < 1 := by
  rw [ratio,div_lt_one (by exact_mod_cast base_pos b)]
  exact_mod_cast Nat.lt_succ_self _

theorem exponent_pos : 0 < exponent b := neg_pos.mpr (Real.log_neg ratio_pos ratio_small)

theorem exponent_cap : exponent b ≤ Real.log 2 := by
  have h : (1:ℝ)/2 ≤ ratio b := by
    rw [ratio,div_le_div_iff₀ (by norm_num) (by exact_mod_cast base_pos b),base,
      Nat.cast_add,Nat.cast_one]
    linarith only [show (1:ℝ) ≤ ↑(b*b:ℕ) from by exact_mod_cast (Nat.mul_pos (NeZero.pos b) (NeZero.pos b))]
  have l := Real.log_le_log (by norm_num : 0 < (1:ℝ)/2) h
  rw [one_div,Real.log_inv] at l
  exact neg_le.mp l

theorem choose_base (d : ℕ) : ∃ b : ℕ, 1 < b ∧ d * exponent b < Real.log b := by
  let b := 2^(d+1)
  have h : 1 < b := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  haveI : NeZero b := ⟨(Nat.zero_lt_of_lt h).ne'⟩
  refine ⟨b,h,lt_of_le_of_lt (mul_le_mul_of_nonneg_left exponent_cap (Nat.cast_nonneg d)) ?_⟩
  simp only [b,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
  linarith only [Real.log_pos (by norm_num : (1:ℝ) < 2)]

def system (d : Frame A E) (b : ℕ) [NeZero b] : SimInput (SymbolPair A b) E where
  b a := ((digit a.2:ℝ) / (base b:ℝ)) • d.axis
  U a := d.step a.1
  r _ := ratio b
  pos _ := ratio_pos
  small _ := ratio_small

theorem closed_group (d : Frame A E) :
    closure (op '' (Subgroup.closure (range (system d b).U) : Set (O E))) = special E := by
  have h : range (system d b).U = range d.step := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.1,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨(a,0,0),rfl⟩
  rw [h]
  exact d.dense

end Example

end CutOverlaps.History.Tail
end

/-! Expansion for actual similarity products with a constant ratio and a telescoping orthogonal cocycle. No stochastic assumptions enter this identity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Peel
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem expand (g : SimInput A E) {r : ℝ} (ratio : ∀ a, g.r a = r)
    (x : Path A) (s : ℕ → E ≃ₗᵢ[ℝ] E) {n : ℕ}
    (h : ∀ i : ℕ, i < n → g.U (x i) = s i * (s (i+1))⁻¹) (z : E) :
    points g.f (chunk n x) z =
      (∑ i : Fin n, r^i.val • (s 0 * (s i.val)⁻¹) (g.b (x i.val))) +
      r^n • (s 0 * (s n)⁻¹) z := by
  induction n generalizing z with
  | zero =>
    simp only [chunk,List.ofFn_zero,Finset.univ_eq_empty,Finset.sum_empty,
      zero_add,pow_zero,one_smul,mul_inv_cancel]
    rfl
  | succ n ih =>
    rw [chunk_add,chunk_one,show shift n x 0 = x n by simp [shift],
      show points g.f (chunk n x ++ [x n]) z = points g.f (chunk n x) (g.f (x n) z) from
        move_append (AffineEquiv.toEquiv ∘ g.f) (chunk n x) [x n] z,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,SimInput.act,ratio,h n (Nat.lt_succ_self n),
      map_add,map_smul,smul_add,←add_assoc]
    rw [←mul_smul,←pow_succ]
    have act (u v : E ≃ₗᵢ[ℝ] E) (x : E) : u (v x) = (u*v) x := rfl
    rw [act,mul_assoc,inv_mul_cancel_left]

end Peel

end CutOverlaps.History.Tail
end
