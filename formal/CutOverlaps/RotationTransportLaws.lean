import CutOverlaps.RotationInduction

/-! Mixing finite word distributions preserves the exact
marginals and the costs of couplings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable {K : Type*} [Fintype K] {M : Set (Turn K)} {B η : ℝ}
    {R : X → RatioMark K} {a : I → ℝ} {q : I → X → ℝ}

theorem mix_law (ha : law a) (h : ∀ i, law (q i)) : law (mix a q) :=
  ⟨fun x => Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i) ((h i).1 x),
    (mix_total h a).trans ha.2⟩

theorem mix_mean (a : I → ℝ) (q : I → X → ℝ) (F : X → ℝ) :
    mean (mix a q) F = mean a (fun i => mean (q i) F) := by
  unfold mean mix
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype Y] in
theorem image_mix (a : I → ℝ) (q : I → X → ℝ) (f : X → Y) :
    image f (mix a q) = mix a (fun i => image f (q i)) := by
  funext y
  unfold image mix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases eq : f x = y <;> simp [eq]

omit [Fintype X] in
theorem mix_live {x : X} (h : mix a q x ≠ 0) : ∃ i, q i x ≠ 0 := by
  by_contra! hz
  apply h
  simp [mix,hz]

omit [Fintype X] in
theorem product_mix [DecidableEq I] (a : Y → ℝ) (q : Y → X → ℝ) (w : I → X) :
    mix (product (fun _ : I => a)) (fun z : I → Y => product (fun i => q (z i))) w =
      ∏ i, mix a q (w i) := by
  unfold mix product
  rw [Fintype.prod_sum (κ := fun _ : I => Y) (fun i y => a y * q y (w i))]
  simp only [Finset.prod_mul_distrib]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Finite transport on a fixed prefix keeps its scalar ratio exact.
The source distribution is chosen once, before the direction or group
element is specified. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable {K : Type*} [Fintype K] {M : Set (Turn K)} {B η : ℝ}
    {R : X → RatioMark K} {a : I → ℝ} {q : I → X → ℝ}

def travel (R : X → RatioMark K) (U : Turn K) (θ : Space K) (z : X × X) :=
  dist ((R z.1).unitaryPart.symm θ) ((R z.2).unitaryPart.symm (U θ))

structure Pairing (R : X → RatioMark K) (u : X → ℝ) (U : Turn K)
    (θ : Space K) (η : ℝ) (w : X × X → ℝ) : Prop where
  prob : law w
  left : image Prod.fst w = u
  right : image Prod.snd w = u
  scale : ∀ z, w z ≠ 0 → (R z.1).ratio = (R z.2).ratio
  cheap : mean w (travel R U θ) ≤ η

def mirrored (R : X → RatioMark K) (M : Set (Turn K)) (B η : ℝ) (u : X → ℝ) :=
  ∀ θ : Space K, ‖θ‖ ≤ B → ∀ U ∈ M, ∃ w, Pairing R u U θ η w

theorem mirrored.mix (ha : law a) (h : ∀ i, mirrored R M B η (q i)) :
    mirrored R M B η (mix a q) := by
  intro θ le U hu
  choose w hw using fun i => h i θ le U hu
  refine ⟨Offer.mix a w,mix_law ha (fun i => (hw i).prob),?_,?_,?_,?_⟩
  · rw [image_mix]
    simp only [fun i => (hw i).left]
  · rw [image_mix]
    simp only [fun i => (hw i).right]
  · intro z nz
    obtain ⟨i,pos⟩ := mix_live nz
    exact (hw i).scale z pos
  rw [mix_mean]
  exact ha.mean_le fun i _ => (hw i).cheap

variable {A : Type*} {n l : ℕ} {s' : A → RatioMark K}

def readWord (s : A → RatioMark K) (w : Word A n) :=
  Shuffle.mark s (List.ofFn w)

def readRun (s : A → RatioMark K) (w : Run A n l) :=
  readWord s (Bind.pack A n l w)

variable [Fintype A]

def smooths (s : A → RatioMark K) (M : Set (Turn K)) (P : Property A)
    (l : ℕ) (B η : ℝ) :=
  ∀ {n : ℕ} (q : Fin l → Word A n → ℝ), (∀ i, law (q i)) → (∀ i, P n (q i)) →
    ∃ u : Run A n l → ℝ, law u ∧ (∀ w, u w ≤ 2 * product q w) ∧
      mirrored (readRun s) M B η u

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Smoothing the last fixed number of independent factors.
The reference law is a product of stationary word marginals. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def repeatLaw (n l : ℕ) (w : Run A n l) := ∏ i, mass p (w i)

def stage (s : A → RatioMark K) (M : Set (Turn K)) (B η : ℝ) (n l : ℕ) :=
  ∃ u : Run A n l → ℝ, law u ∧ (∀ w, u w ≤ (2*8^l) * repeatLaw p n l w) ∧
    mirrored (readRun s) M B η u

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem stage_of_smooth (smooth : smooths s M P l B η)
    (e : Ensemble (mass p) (P n)) : stage p s M B η n l := by
  let a : (Fin l → Fin e.k) → ℝ := product (fun _ => e.a)
  have ha : law a := product_law (fun _ => e.weights)
  choose u prob le ok using fun z : Fin l → Fin e.k =>
    smooth (fun i => e.q (z i)) (fun i => e.prob _) (fun i => e.good _)
  refine ⟨mix a u,mix_law ha prob,fun w => ?_,mirrored.mix ha ok⟩
  have one : mix a u w ≤ 2 * ∏ i, mix e.a e.q (w i) := by
    rw [←product_mix e.a e.q w]
    unfold mix
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le z w) (ha.1 z)
  have bound := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => e.law_mix.1 (w i)) (fun i _ => e.bound (w i))
  refine (one.trans (mul_le_mul_of_nonneg_left bound (by norm_num))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]
  rfl

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert a finite probability into a genuine measure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable {K : Type*} [Fintype K] {M : Set (Turn K)} {B η : ℝ}
    {R : X → RatioMark K} {a : I → ℝ} {q : I → X → ℝ}
variable [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]

def measure (u : X → ℝ) := Measure.sum fun i => ENNReal.ofReal (u i) • Measure.dirac i

omit [MeasurableSingletonClass X] in
theorem law.prob (h : law u) : IsProbabilityMeasure (measure u) := by
  constructor
  rw [measure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2,ENNReal.ofReal_one]

theorem single (u : X → ℝ) (x : X) : measure u {x} = ENNReal.ofReal (u x) := by
  rw [measure,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  intro y _ ne
  simp [ne]

theorem law.real (h : law u) (x : X) : (measure u).real {x} = u x := by
  rw [measureReal_def,single,ENNReal.toReal_ofReal (h.1 x)]

theorem law.integral (h : law u) (F : X → ℝ) :
    (∫ x, F x ∂measure u) = mean u F := by
  haveI := h.prob
  rw [integral_fintype Integrable.of_finite]
  simp only [h.real,smul_eq_mul,mean]

theorem law.event (h : law u) (T : Set X) :
    (measure u).real T = cost u T := by
  haveI := h.prob
  rw [← Ballot.mark_mean (measure u) (Set.toFinite T).measurableSet,h.integral]
  simp only [Ballot.mark,indicator,mean,cost,mul_ite,mul_one,mul_zero]

theorem law.map (h : law u) (f : X → Y) :
    (measure u).map f = measure (image f u) := by
  haveI := h.prob
  haveI := (image_law f h).prob
  apply Measure.ext_of_singleton
  intro y
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ←measureReal_def,←measureReal_def,map_measureReal_apply (measurable_of_finite f)
      (measurableSet_singleton _),h.event,(image_law f h).real]
  rfl

theorem control {D : ℝ} (pd : 0 ≤ D) (le : ∀ x, u x ≤ D*v x) :
    MobiusOverlaps.Cuts.Controls (measure v) (measure u) D 0 := by
  intro f _ _
  rw [lintegral_fintype,lintegral_fintype,ENNReal.ofReal_zero,add_zero,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [single,single,mul_left_comm (ENNReal.ofReal D),←ENNReal.ofReal_mul pd]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le x)) _

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! The reference experiment consists of a fixed number of independent
segments, each with its true stationary marginal. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def reference (n : ℕ) : ℕ → Measure (Path A)
  | 0 => p.law
  | l+1 => glue n p.law (reference n l)

instance reference_prob (n l : ℕ) : IsProbabilityMeasure (reference p n l) := by
  induction l with
  | zero => exact p.prob
  | succ l ih =>
    rw [reference]
    infer_instance

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem reference_control (n : ℕ → ℕ) (l : ℕ) :
    controlled p (fun m => reference p (n m) l) := by
  induction l with
  | zero =>
    intro η pe
    obtain ⟨D,big,ctl⟩ := truncate (Measure.AbsolutelyContinuous.rfl (μ := p.law)) pe
    exact ⟨D,big,Eventually.of_forall fun _ => ctl⟩
  | succ l ih => exact ih.prepend n

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem measurable_runs (n l : ℕ) : Measurable (runs (A := A) n l) :=
  measurable_pi_lambda _ fun _ => (measurable_block _ _).comp (measurable_shift _)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem read_glue (n l : ℕ) (x y : Path A) :
    runs n (l+1) (joinAt n (x,y)) = Fin.cons (MobiusOverlaps.Cuts.block 0 n x) (runs n l y) := by
  rw [←Fin.cons_self_tail (runs _ _ _),runs_tail]
  have head : runs n (l+1) (joinAt n (x,y)) 0 = MobiusOverlaps.Cuts.block 0 n x := by
    simp only [runs,Fin.val_zero,Nat.mul_zero,Nat.cast_zero,
      MobiusOverlaps.Cuts.shift_zero,id_eq,front_block]
  rw [head]
  congr 1
  funext i j
  simp only [runs,MobiusOverlaps.Cuts.block]
  exact fresh_tail _ _ _ _ (by omega)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! The independent reference reads exactly the product of
stationary word masses at the prescribed consecutive slots. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

omit [Fintype A] [Nonempty A] in
theorem reference_word (n l : ℕ) (w : Run A n l) :
    (reference p n l).real (runs n l ⁻¹' {w}) = repeatLaw p n l w := by
  induction l with
  | zero =>
    have full : runs n 0 ⁻¹' {w} = univ := eq_univ_of_forall fun _ =>
      show runs n 0 _ = w from Subsingleton.elim _ _
    rw [full,probReal_univ]
    simp [repeatLaw]
  | succ l ih =>
    let S := runs n (l+1) ⁻¹' {w}
    have ms : MeasurableSet S := measurable_runs _ _ (measurableSet_singleton _)
    have e : joinAt n ⁻¹' S = cylinder 0 (w 0) ×ˢ (runs n l ⁻¹' {Fin.tail w}) := by
      ext ⟨x,y⟩
      change runs n (l+1) (joinAt n (x,y)) = w ↔
        MobiusOverlaps.Cuts.block 0 n x = w 0 ∧ runs n l y = Fin.tail w
      rw [read_glue]
      change Fin.consEquiv (fun _ => Word A n) (_,_) = w ↔ _
      rw [Equiv.apply_eq_iff_eq_symm_apply]
      exact Prod.mk.injEq _ _ _ _ |>.to_iff
    rw [reference,glue,map_measureReal_apply (measurable_joinAt _) ms,e,
      measureReal_prod_prod,ih]
    simp only [repeatLaw,Fin.prod_univ_succ]
    rfl

omit [Nonempty A] in
theorem reference_map (n l : ℕ) :
    (reference p n l).map (runs n l) = measure (repeatLaw p n l) := by
  apply Measure.ext_of_singleton
  intro w
  rw [single,←reference_word,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.map_apply (measurable_runs _ _) (measurableSet_singleton _)]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Attach independent left and right exteriors to a sampled
prefix. They will be shared in the two copies of a coupling. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Extended (A X : Type*) := (X × Path A) × Path A

def outer (μ : Measure X) := (μ.prod p.law).prod p.law

instance outer_prob (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (outer p μ) := by unfold outer;infer_instance

def carry (A : Type*) (f : X → Y) : Extended A X → Extended A Y :=
  Prod.map (Prod.map f id) id

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem measurable_carry {f : X → Y} (mf : Measurable f) :
    Measurable (carry A f) := (mf.prodMap measurable_id).prodMap measurable_id

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem outer_map (μ : Measure X) [SFinite μ] {f : X → Y} (mf : Measurable f) :
    (outer p μ).map (carry A f) = outer p (μ.map f) := by
  unfold outer carry
  rw [←Measure.map_prod_map _ _ (mf.prodMap measurable_id) measurable_id,
    ←Measure.map_prod_map _ _ mf measurable_id,Measure.map_id]

def around (n : ℕ) (z : Extended A (Path A)) := joinAt 0 (z.2,joinAt n z.1)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem measurable_around (n : ℕ) : Measurable (around (A := A) n) :=
  (measurable_joinAt _).comp (measurable_snd.prodMk
    ((measurable_joinAt _).comp measurable_fst))

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem around_map (μ : Measure (Path A)) [IsProbabilityMeasure μ] (n : ℕ) :
    (outer p μ).map (around n) = glue 0 p.law (glue n μ p.law) := by
  have e : around (A := A) n = joinAt 0 ∘ Prod.swap ∘ Prod.map (joinAt n) id := rfl
  rw [outer,e,←Measure.map_map (measurable_joinAt _)
    (measurable_swap.comp ((measurable_joinAt n).prodMap measurable_id)),
    ←Measure.map_map measurable_swap ((measurable_joinAt n).prodMap measurable_id),
    ←Measure.map_prod_map _ _ (measurable_joinAt _) measurable_id,
    Measure.map_id,Measure.prod_swap]
  rfl

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Patch a sampled string into the nonnegative coordinates.
The independent exteriors discard any arbitrary extension of it. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def patch (n l : ℕ) :=
  around (Bind.size n l) ∘ carry A (fun w : Run A n l => extend (Bind.pack A n l w))

theorem measurable_patch (n l : ℕ) : Measurable (patch (A := A) n l) :=
  (measurable_around _).comp (measurable_carry (measurable_of_finite _))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem around_eq {x z : Path A} (h : MobiusOverlaps.Cuts.block 0 n x =
    MobiusOverlaps.Cuts.block 0 n z) (y w : Path A) :
    around n ((x,y),w) = around n ((z,y),w) := by
  funext i
  simp only [around,joinAt,splice,MobiusOverlaps.Cuts.shift,Nat.cast_zero,
    neg_zero,add_zero]
  by_cases neg : i < 0
  · rw [if_pos neg,if_pos neg]
  rw [if_neg neg,if_neg neg]
  by_cases short : i < (n:ℤ)
  · rw [if_pos short,if_pos short]
    have e := congrFun h ⟨i.toNat,by omega⟩
    simpa only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add,
      Int.toNat_of_nonneg (le_of_not_gt neg)] using e
  rw [if_neg short,if_neg short]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem patch_eq (n l : ℕ) :
    patch (A := A) n l ∘ carry A (runs n l) = around (Bind.size n l) := by
  funext z
  change around _ ((extend (Bind.pack A n l (runs n l z.1.1)),z.1.2),z.2) = _
  apply around_eq
  rw [read_extend,pack_runs]

def draw (u : Run A n l → ℝ) :=
  (outer p (measure u)).map (patch n l)

theorem draw_prob {u : Run A n l → ℝ} (h : law u) : IsProbabilityMeasure (draw p u) := by
  haveI := h.prob
  exact Measure.isProbabilityMeasure_map (measurable_patch _ _).aemeasurable

theorem honest (n l : ℕ) :
    draw p (repeatLaw p n l) =
      glue 0 p.law (glue (Bind.size n l) (reference p n l) p.law) := by
  rw [draw,←reference_map,←outer_map p _ (measurable_runs n l),
    Measure.map_map (measurable_patch _ _) (measurable_carry (measurable_runs _ _)),
    patch_eq,around_map]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A uniformly bounded bias on a fixed product of stationary
marginals yields an admissible two-sided sampling scheme. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {P : Property A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem unbiased (b : ℕ → ℕ) (l : ℕ) :
    controlled p (fun m => draw p (repeatLaw p (b m) l)) := by
  simp_rw [honest]
  exact ((reference_control p b l).extend (fun m => Bind.size (b m) l)).prepend (fun _ => 0)

theorem draw_control (b : ℕ → ℕ) {D : ℝ} (big : 1 ≤ D)
    (u : ∀ m, Run A (b m) l → ℝ)
    (le : ∀ m w, u m w ≤ D * repeatLaw p (b m) l w) :
    controlled p (fun m => draw p (u m)) := by
  intro ε pe
  have pd := zero_lt_one.trans_le big
  have small := div_pos pe pd
  obtain ⟨C,live,h⟩ := unbiased p b l _ small
  refine ⟨D*C,one_le_mul_of_one_le_of_one_le big live,?_⟩
  filter_upwards [h] with m hm
  have extra := (((control pd.le (le m)).independent p.law).independent p.law).map
    (measurable_patch (A := A) (b m) l)
  have bound := hm.trans extra pd.le small.le le_rfl
  rwa [add_zero,mul_div_cancel₀ _ pd.ne'] at bound

theorem stage_draw {b : ℕ → ℕ} {η : ℕ → ℝ}
    (ok : ∀ j, stage p s M B (η j) (b j) l) :
    ∃ u : ∀ j, Run A (b j) l → ℝ,
      controlled p (fun j => draw p (u j)) ∧ ∀ j,
        law (u j) ∧ mirrored (readRun s) M B (η j) (u j) := by
  choose u h using ok
  have big : (1:ℝ) ≤ 2*8^l := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))
  exact ⟨u,draw_control p _ big u (fun j => (h j).2.1),fun j => ⟨(h j).1,(h j).2.2⟩⟩

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! After the chosen prefix the two samples use the same suffix.
Its orthogonal action preserves the matching error exactly. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l m h : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {θ : Space K} {U : Turn K}

theorem exterior_product (s : A → RatioMark K) (b t : ℕ) (x y z : Path A) :
    multiply s (b+t) (around b ((x,y),z)) = multiply s b x * multiply s t y := by
  have discard : multiply s (b+t) (around b ((x,y),z)) =
      multiply s (b+t) (joinAt b (x,y)) := by
    apply multiply_depends
    funext i
    simp only [MobiusOverlaps.Cuts.block,around,joinAt,splice,MobiusOverlaps.Cuts.shift,
      Nat.cast_zero,neg_zero,add_zero,zero_add]
    rw [if_neg (by omega)]
  rw [discard,multiply_add,multiply_depends s b (front_block b x y)]
  congr 1
  apply multiply_depends
  funext i
  exact fresh_tail _ _ _ _ (by omega)

theorem patch_product [Nonempty A] (s : A → RatioMark K)
    (w : Run A n l) (y z : Path A) (le : Bind.size n l ≤ m) :
    multiply s m (patch n l ((w,y),z)) =
      readRun s w * multiply s (m-Bind.size n l) y := by
  have eq := exterior_product s (Bind.size n l) (m-Bind.size n l)
    (extend (Bind.pack A n l w)) y z
  rw [Nat.add_sub_of_le le,← Shuffle.product_path s (Bind.size n l),read_extend] at eq
  exact eq

theorem reverse_product (X Y : RatioMark K) (θ : Space K) :
    (X*Y).unitaryPart.symm θ = Y.unitaryPart.symm (X.unitaryPart.symm θ) := by
  apply (X*Y).unitaryPart.injective
  rw [LinearIsometryEquiv.apply_symm_apply,compose_unitary,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem preserve [Nonempty A] (y z : Path A) (le : Bind.size n l ≤ m)
    {w : Run A n l × Run A n l} (scale : (readRun s w.1).ratio = (readRun s w.2).ratio)
    (near : travel (readRun s) U θ w ≤ period (3*h)) :
    Transport.matching s m h U θ (patch n l ((w.1,y),z)) (patch n l ((w.2,y),z)) := by
  unfold Transport.matching Transport.angle
  rw [patch_product s _ _ _ le,patch_product s _ _ _ le,reverse_product,reverse_product]
  refine ⟨congrArg (· * (multiply s (m-Bind.size n l) y).ratio) scale,?_⟩
  rw [(multiply s (m-Bind.size n l) y).unitaryPart.symm.isometry.dist_eq]
  exact near

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert a finite mean error into a failure probability.
The equality of scalar labels is exact on every positive atom. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l m h : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {θ : Space K} {U : Turn K}
variable {X : Type*} [Fintype X] {R : X → RatioMark K}
    {u : X → ℝ} {w : X × X → ℝ}

def bad (R : X → RatioMark K) (U : Turn K) (θ : Space K) (a : ℝ) :=
  {z : X × X | ¬ ((R z.1).ratio = (R z.2).ratio ∧ travel R U θ z ≤ a)}

theorem Pairing.bad_le (e : Pairing R u U θ η w) {a : ℝ} (pa : 0 < a)
    (low : η ≤ a*a) : cost w (bad R U θ a) ≤ a := by
  apply le_of_mul_le_mul_right _ pa
  rw [cost,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (e.cheap.trans low)
  intro z _
  by_cases zero : w z = 0
  · simp [zero]
  by_cases no : z ∈ bad R U θ a
  · rw [if_pos no]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge fun h => no ⟨e.scale z zero,h⟩) (e.prob.1 z)
  rw [if_neg no,zero_mul]
  exact mul_nonneg (e.prob.1 z) dist_nonneg

variable [MeasurableSpace A] (p : Process A)
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem outer_event (h : law u) (S : Set X) :
    (outer p (measure u)).real {z | z.1.1 ∈ S} = cost u S := by
  haveI := h.prob
  have e : {z : Extended A X | z.1.1 ∈ S} = (S ×ˢ univ) ×ˢ univ := by
    ext z
    simp
  rw [outer,e,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,
    mul_one,mul_one,h.event]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Finite prefix transport implies the required two-sided coupling
at every longer observation length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent
variable {A K : Type*} [Fintype K] {n l m h : ℕ} {s : A → RatioMark K}
    {M : Set (Turn K)} {B η : ℝ} {θ : Space K} {U : Turn K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {u : Run A n l → ℝ}

def projectSlot (f : X → Run A n l) := patch n l ∘ carry A f

theorem projectSlot_meas (f : X → Run A n l) : Measurable (projectSlot f) :=
  (measurable_patch n l).comp (measurable_carry (measurable_of_finite _))

theorem projectSlot_map {w : X → ℝ} (h : law w)
    {f : X → Run A n l} (eq : image f w = u) :
    (outer p (measure w)).map (projectSlot f) = draw p u := by
  haveI := h.prob
  rw [projectSlot,←Measure.map_map (measurable_patch _ _)
    (measurable_carry (measurable_of_finite _)), outer_map p _ (measurable_of_finite _),
    h.map,eq]
  rfl

theorem draw_stable (ok : mirrored (readRun s) M B η u) (le : Bind.size n l ≤ m)
    (small : η ≤ period (3*h)*period (3*h)) :
    Transport.stable s ⊥ M (draw p u) m h B := by
  intro θ _ cap U allowed
  obtain ⟨w,e⟩ := ok θ cap U allowed
  let X := Run A n l
  let f := projectSlot (A := A) (Prod.fst : X × X → X)
  let g := projectSlot (A := A) (Prod.snd : X × X → X)
  let Y := fun z => (f z,g z)
  have hf : Measurable f := projectSlot_meas _
  have hg : Measurable g := projectSlot_meas _
  have hy : Measurable Y := hf.prodMk hg
  haveI := e.prob.prob
  let μ := outer p (measure w)
  refine ⟨μ.map Y,Measure.isProbabilityMeasure_map hy.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hy]
    exact projectSlot_map p e.prob e.left
  · rw [Measure.map_map measurable_snd hy]
    exact projectSlot_map p e.prob e.right
  rw [map_measureReal_apply hy (Mirror.bad_meas _ _ _ _ _)]
  have pay := e.bad_le (period_pos _) small
  rw [←outer_event p e.prob] at pay
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) pay
  intro z no
  by_contra h
  obtain ⟨same,near⟩ := not_not.mp h
  exact no (preserve z.1.2 z.2 le same near)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Choose a level of the geometric length schedule under every
large observation length. No rate of convergence of the source is used. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
open Orbit CompactTurn
open Independent

def index (C l m : ℕ) := Nat.log C m - (l+1)

theorem later {C : ℕ} (big : 2 ≤ C) (l : ℕ) :
    Tendsto (index C l) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (C^(j+(l+1)))] with m h
  exact Nat.le_sub_of_add_le (Nat.le_log_of_pow_le big h)

theorem fit {C : ℕ} (big : 2 ≤ C) (l : ℕ) {b : ℕ → ℕ}
    (le : ∀ j, 0 < b j ∧ b j ≤ C^(j+1)) :
    ∀ᶠ m : ℕ in atTop, Bind.size (b (index C l m)) l ≤ m := by
  filter_upwards [eventually_ge_atTop (C^(l+1)),eventually_gt_atTop 0] with m high pos
  have log := Nat.le_log_of_pow_le (show 1 < C from big) high
  have len : l ≤ C^l := (Nat.lt_pow_self big).le
  rw [size_eq]
  refine (Nat.mul_le_mul (le _).2 len).trans ?_
  rw [←pow_add,show index C l m + 1 + l = Nat.log C m by unfold index;omega]
  exact Nat.pow_log_le_self _ pos.ne'

theorem window {C : ℕ} (big : 2 ≤ C) (l : ℕ) {D : ℝ} (pd : 0 < D) :
    ∃ B : ℝ, ∀ m : ℕ, 0 < m →
      Rhythm.rangeAt D m ≤ B * ((index C l m : ℝ)+1) := by
  have p2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pc : 1 < (C:ℝ) := by exact_mod_cast (show 1 < C from big)
  have lc := Real.log_pos pc
  refine ⟨D * (1 + ((l:ℝ)+2) * Real.log C / Real.log 2),fun m pos => ?_⟩
  have cap : (m:ℝ) ≤ (C:ℝ)^(Nat.log C m + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < C from big) m).le
  have lo := Real.log_le_log (by positivity) cap
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at lo
  have near : (Nat.log C m:ℝ)+1 ≤ (index C l m:ℝ) + ((l:ℝ)+2) := by
    exact_mod_cast (show Nat.log C m + 1 ≤ index C l m + (l+2) by unfold index;omega)
  have cap' : (Nat.log C m:ℝ)+1 ≤ ((l:ℝ)+2)*((index C l m:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (index C l m), Nat.cast_nonneg (α := ℝ) l]
  have le := lo.trans (mul_le_mul_of_nonneg_right cap' lc.le)
  unfold Rhythm.rangeAt Grid.symbolBits
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ pd.le
  field_simp
  nlinarith only [le,mul_nonneg p2.le (Nat.cast_nonneg (α := ℝ) (index C l m))]

end Offer
end CutOverlaps.Dictionary.MetricCode
end
