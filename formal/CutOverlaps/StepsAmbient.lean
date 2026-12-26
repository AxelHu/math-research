import CutOverlaps.PairCosetPlanar
import CutOverlaps.PairNormalCriterion
import CutOverlaps.PairSliceOrdinary
import CutOverlaps.RotationFormula

/-! The minimum at the zero kernel gives the actual measure dimension
exactly when the global dimension formula holds. Even if only the
global and conditional dimension assertions are assumed, uniqueness
of fibre dimensions recovers every projected minimum. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.Dictionary.MetricCode.Ambient
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {b : A → Space K}
    {V L T : Plane K} {o : Space K}

theorem unique {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {D E : ℝ} (d : Ball.Hausdorff μ D) (e : Ball.Hausdorff μ E) :
    D = E := by
  obtain ⟨_,x,y⟩ := (d.pointwise.and e.pointwise).exists
  exact tendsto_nhds_unique x y

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}

def Global (s : A → RatioMark K) (b : A → Space K) (p : Process A) : Prop :=
  ∃ D, IsLeast (scores s b p ⊥) D ∧ Ball.Hausdorff (law s b p) D

def Conditional (s : A → RatioMark K) (b : A → Space K) (p : Process A) : Prop :=
  ∃ D, IsLeast (scores s b p ⊥) D ∧ Ball.Hausdorff (law s b p) D ∧
    ∀ V, invariant s V → ∃ d, IsLeast (scores s b p V) d ∧
      ∀ᵐ z ∂(p.law.map (coding s b)).map (perpendicular V),
        Ball.Hausdorff (condDistrib id (perpendicular V) (p.law.map (coding s b)) z) (D - d)

def Complete (s : A → RatioMark K) (b : A → Space K) (p : Process A) : Prop :=
  ∃ D, IsLeast (scores s b p ⊥) D ∧ Ball.Hausdorff (law s b p) D ∧
    ∀ V, invariant s V → ∃ d, IsLeast (scores s b p V) d ∧
      Ball.Hausdorff ((law s b p).map (perpendicular V)) d ∧
      ∀ᵐ z ∂(p.law.map (coding s b)).map (perpendicular V),
        Ball.Hausdorff (condDistrib id (perpendicular V) (p.law.map (coding s b)) z) (D - d)

theorem Complete.conditional (h : Complete s b p) : Conditional s b p := by
  obtain ⟨D,least,dim,all⟩ := h
  refine ⟨D,least,dim,fun V v => ?_⟩
  obtain ⟨d,m,_,u⟩ := all V v
  exact ⟨d,m,u⟩

variable (h : Report s b p) (f : fibres s b p)
include h

theorem global_iff : Global s b p ↔ IsLeast (scores s b p ⊥) (projected s b p ⊥) := by
  haveI : IsProbabilityMeasure (law s b p) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  constructor
  · rintro ⟨D,least,dim⟩
    rwa [←unique dim h.whole]
  exact fun least => ⟨_,least,h.whole⟩

include f

theorem complete_of_ordinary (ok : ordinary s b p) : Complete s b p :=
  ⟨_,ok _ inv_bot,h.whole,fun V v => ⟨_,ok V v,h.quotient V v,f V v⟩⟩

theorem ordinary_of_conditional (ok : Conditional s b p) : ordinary s b p := by
  haveI : IsProbabilityMeasure (p.law.map (coding s b)) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  obtain ⟨D,_,dim,all⟩ := ok
  have e : D = projected s b p ⊥ := unique (μ := p.law.map (coding s b)) dim h.whole
  intro V v
  haveI : IsProbabilityMeasure ((p.law.map (coding s b)).map (perpendicular V)) :=
    Measure.isProbabilityMeasure_map (perpendicular V).continuous.measurable.aemeasurable
  obtain ⟨d,least,cond⟩ := all V v
  obtain ⟨z,m,n⟩ := (cond.and (f V v)).exists
  have eq := unique m n
  rw [e,sub_right_inj] at eq
  rwa [←eq]

theorem conditional_iff : Conditional s b p ↔ ordinary s b p :=
  ⟨ordinary_of_conditional h f,fun ok => (complete_of_ordinary h f ok).conditional⟩

theorem complete_iff : Complete s b p ↔ ordinary s b p :=
  ⟨fun ok => ordinary_of_conditional h f ok.conditional,complete_of_ordinary h f⟩

end CutOverlaps.Dictionary.MetricCode.Ambient
end

/-! The origin can be chosen anywhere in the affine span of the actual
coding. Both the direction and the translated letter offsets are
obtained from the original maps, even for a singleton attractor. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.Dictionary.MetricCode.Ambient
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {b : A → Space K}
    {V L T : Plane K} {o : Space K}

def span (s : A → RatioMark K) (b : A → Space K) : Plane K :=
  (affineSpan ℝ (Set.range (coding s b))).direction

def offsets (s : A → RatioMark K) (b : A → Space K) (o : Space K) (i : A) :=
  b i + (s i).act o - o

def differences (s : A → RatioMark K) (b : A → Space K) :=
  Set.range fun z : Path A × Path A => coding s b z.1 - coding s b z.2

theorem span_eq (s : A → RatioMark K) (b : A → Space K) :
    span s b = Submodule.span ℝ (differences s b) := by
  rw [span,direction_affineSpan,vectorSpan_def]
  apply congrArg (Submodule.span ℝ)
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨(x,y),rfl⟩
  rintro ⟨⟨x,y⟩,rfl⟩
  exact ⟨_,mem_range_self x,_,mem_range_self y,rfl⟩

def push (i : A) (x : Path A) : Path A := fun n => if n = 0 then i else x (n-1)

theorem push_word (s : A → RatioMark K) (b : A → Space K) (i : A) (x : Path A) (n : ℕ) :
    multiply (Affine.letter (RatioMark.linear s) b) (n+1) (push i x) 0 =
      b i + (s i).act (multiply (Affine.letter (RatioMark.linear s) b) n x 0) := by
  have e : block 0 n (shift 1 (push i x)) = block 0 n x := by
    funext k
    simp only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,push]
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [Nat.add_comm,multiply_add,Nat.cast_one,multiply_depends _ n e]
  simp [multiply,push]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}

variable (h : Report s b p)
include h

theorem push_code (i : A) (x : Path A) :
    coding s b (push i x) = b i + (s i).act (coding s b x) := by
  have e := (h.tends (push i x) 0).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,push_word] at e
  have f : Continuous (fun y : Space K => b i + (s i).act y) := by
    simp_rw [RatioMark.act_unitary]
    fun_prop
  exact tendsto_nhds_unique e ((f.tendsto _).comp (h.tends x 0))

theorem invariant_span : invariant s (span s b) := by
  intro i x hx
  rw [span_eq] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    have step : coding s b (push i u) - coding s b (push i v) ∈
        Submodule.span ℝ (differences s b) :=
      Submodule.subset_span ⟨(push i u,push i v),rfl⟩
    rw [push_code h,push_code h,add_sub_add_left_eq_sub,←map_sub,RatioMark.act_unitary] at step
    exact (Submodule.smul_mem_iff _ (s i).pos.ne').mp step
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem offsets_mem (ho : o ∈ affineSpan ℝ (Set.range (coding s b))) (i : A) :
    offsets s b o i ∈ span s b := by
  let x : Path A := fun _ => i
  have offset (y : Path A) : coding s b y - o ∈ span s b :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (mem_range_self _)) ho
  have f : (s i).act (coding s b x - o) ∈ span s b := by
    rw [RatioMark.act_unitary]
    exact Submodule.smul_mem _ _ (invariant_span h i _ (offset x))
  have e := (span s b).sub_mem (offset (push i x)) f
  rw [push_code h,map_sub] at e
  convert e using 1
  unfold offsets
  abel

end CutOverlaps.Dictionary.MetricCode.Ambient
end

/-! Changing the origin conjugates all quotient words. Thus both the
scores and the actual projected dimensions agree with those in the
original space, even for a quotient oblique to the affine span. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.Dictionary.MetricCode.Ambient
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {b : A → Space K}
    {V L T : Plane K} {o : Space K}

theorem shifted (s : A → RatioMark K) (b : A → Space K) (o : Space K)
    (w : Path A) (n : ℕ) (x : Space K) :
    multiply (Affine.letter (RatioMark.linear s) (offsets s b o)) n w x =
      multiply (Affine.letter (RatioMark.linear s) b) n w (x+o) - o := by
  induction n generalizing x with
  | zero => exact (add_sub_cancel_right x o).symm
  | succ n ih =>
    change multiply (Affine.letter (RatioMark.linear s) (offsets s b o)) n w
        (offsets s b o (w n) + (s (w n)).act x) =
      multiply (Affine.letter (RatioMark.linear s) b) n w (b (w n) + (s (w n)).act (x+o)) - o
    rw [ih,offsets,map_add]
    congr 2
    abel

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}

theorem same_labels (b : A → Space K) (o : Space K) (v : invariant s V) (n : ℕ) :
    productLabel (induced s (offsets s b o) V) n = productLabel (induced s b V) n := by
  apply Cells.ext
  intro x
  ext y
  rw [quotient_cells_iff v,quotient_cells_iff v]
  simp only [shifted,sub_sub_sub_cancel_right]
  constructor
  · intro h z
    simpa only [sub_add_cancel] using h (z-o)
  exact fun h z => h (z+o)

theorem same_rate (p : Process A) (b : A → Space K) (o : Space K) (v : invariant s V) :
    rateOf (induced s (offsets s b o) V) p = rateOf (induced s b V) p := by
  have lim := rate_limit (induced s (offsets s b o) V) p
  simp only [same_labels b o v] at lim
  exact tendsto_nhds_unique lim (rate_limit _ p)

theorem same_scores (p : Process A) (s : A → RatioMark K) (b : A → Space K) (o : Space K)
    (V : Plane K) : scores s (offsets s b o) p V = scores s b p V := by
  ext y
  constructor
  · rintro ⟨W,le,w,rfl⟩
    exact ⟨W,le,w,by rw [same_rate p b o w]⟩
  rintro ⟨W,le,w,rfl⟩
  exact ⟨W,le,w,by rw [same_rate p b o w]⟩

variable (h : Report s b p)
include h

theorem shifted_code (o : Space K) (w : Path A) :
    coding s (offsets s b o) w = coding s b w - o := by
  have lim := (h.tends w (0+o)).sub_const o
  simp only [←shifted] at lim
  exact lim.limUnder_eq

theorem same_span (o : Space K) : span s (offsets s b o) = span s b := by
  rw [span_eq,span_eq]
  simp only [differences,shifted_code h,sub_sub_sub_cancel_right]

theorem same_projected (o : Space K) (v : invariant s V) :
    projected s (offsets s b o) p V = projected s b p V := by
  let u := perpendicular V ∘ coding s b
  let t := perpendicular V ∘ coding s (offsets s b o)
  have mv := (perpendicular V).continuous.measurable
  have ms : Measurable (coding s (offsets s b o)) := by
    rw [show coding s (offsets s b o) = fun w => coding s b w - o from funext (shifted_code h o)]
    exact h.measurable.sub measurable_const
  have di (x y) : dist (t y) (t x) = dist (u y) (u x) := by
    simp only [t,u,Function.comp_apply,shifted_code h,map_sub,dist_sub_right]
  have a : Ball.Hausdorff (p.law.map u) (projected s b p V) := by
    simpa only [law,Measure.map_map mv h.measurable] using h.quotient V v
  have d : 0 ≤ projected s b p V := ENNReal.toReal_nonneg
  have target := Curve.transport (mv.comp h.measurable) (mv.comp ms) zero_lt_one
    (fun x y => (di x y).le.trans_eq (one_mul _).symm)
    (fun x y => (di x y).ge.trans_eq (one_mul _).symm) d a.pointwise
  rw [projected,law,Measure.map_map mv ms,target.lower,ENNReal.toReal_ofReal d]

theorem same_ordinary (o : Space K) :
    ordinary s (offsets s b o) p ↔ ordinary s b p := by
  apply forall_congr'
  intro V
  apply forall_congr'
  intro v
  rw [same_scores,same_projected h o v]

end CutOverlaps.Dictionary.MetricCode.Ambient
end

/-! Ambient-space criteria for finite similarity systems. The normal
space is computed from the full attractor, and the original translations
are retained in all measure, projection and conditional conclusions. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.Dictionary.MetricCode.Ambient
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {b : A → Space K}
    {V L T : Plane K} {o : Space K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}

/-- The restricted minimizer is below every other minimizer by inclusion.
Only the restricted maps use coordinates with origin `o`. -/
structure Criterion (s : A → RatioMark K) (b : A → Space K) (p : Process A) (o : Space K) : Prop where
  stable : invariant s (span s b)
  inside : ∀ i, offsets s b o i ∈ span s b
  reduced : onSpan stable inside p
  minimum : ∃ T, firstRestricted stable inside p T ∧
    (Global s b p ↔ relativeSmall stable inside p T)
  conditional : Conditional s b p ↔ normalSmall stable p
  complete : Complete s b p ↔ normalSmall stable p

theorem criterion (hp : p.Positive) (small : ∀ i, (s i).ratio < 1)
    (ho : o ∈ affineSpan ℝ (Set.range (coding s b))) : Criterion s b p o := by
  have h := report (b := b) p hp small
  have f := fibre_formula (b := b) p small
  have l := invariant_span h
  have into := offsets_mem h ho
  have red := WordTurn.span_minimum p hp small l into
    ((same_span h o).symm.trans (span_eq s (offsets s b o))).le
  have aux := report (b := offsets s b o) p hp small
  obtain ⟨⟨T,least,e⟩,all⟩ := aux.under_span l into red
  rw [same_scores,same_projected h o inv_bot] at e
  rw [same_ordinary h o] at all
  exact ⟨l,into,red,⟨T,least,(global_iff h).trans e⟩,
    (conditional_iff h f).trans all,(complete_iff h f).trans all⟩

/-- Excess of the original ambient quotient rate over the rate on the
affine span. The conditional entropy uses the actual restricted products. -/
theorem Criterion.excess (r : Criterion s b p o) (t : invariant s T) (sub : T ≤ span s b) :
    Tendsto (fun n : ℕ => Cells.entropy p.law univ (productLabel (normalRotation r.stable) n)
      (productLabel (restricted r.stable r.inside T) n) / n) atTop
      (𝓝 (rateOf (induced s b T) p - rateOf (restricted r.stable r.inside T) p)) := by
  have z := normal_limit p r.stable r.inside t sub
  rw [same_rate p b o t] at z
  simp only [restricted_labels r.stable r.inside t sub,restricted_rate p r.stable r.inside t sub]
  exact z

variable {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a < 1)
    (iso : ∀ a x, ‖U a x‖ = ‖x‖)
    (p : Process A)

/-- Proposition on normal rotations for any choice of origin in the
affine span. Neither full span nor a lower bound on its dimension is required. -/
theorem normal (hp : p.Positive) (b : A → Space K) :
    let s := RatioMark.maps ρ U pos small iso
    let L := affineSpan ℝ (Set.range (coding s b))
    (∃ o, o ∈ L) ∧ ∀ o ∈ L, Criterion s b p o := by
  let x : Path A := fun _ => Classical.arbitrary A
  exact ⟨⟨_,mem_affineSpan ℝ (mem_range_self x)⟩,fun _ ho => criterion hp small ho⟩

theorem zero_rotations (hp : p.Positive)
    (zero : Tendsto (fun n : ℕ => entropyOf p (productLabel U n) / n) atTop (𝓝 0))
    (b : A → Space K) : Complete (RatioMark.maps ρ U pos small iso) b p := by
  obtain ⟨h,f,ok⟩ := zero_rotation pos small iso p hp
    (tendsto_nhds_unique (rate_limit U p) zero) b
  exact complete_of_ordinary h f ok

/-- Includes reflections and allows the attractor to be a point. -/
theorem low_dimension (hp : p.Positive) (dim : Fintype.card K ≤ 2) (b : A → Space K) :
    Complete (RatioMark.maps ρ U pos small iso) b p := by
  obtain ⟨h,f,ok⟩ := dimension_two pos small iso p hp dim b
  exact complete_of_ordinary h f ok

end CutOverlaps.Dictionary.MetricCode.Ambient
end
