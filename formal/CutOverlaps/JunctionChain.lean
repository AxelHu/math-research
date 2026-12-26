import CutOverlaps.JunctionFlow
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure

/-! A positive recurrent reversible transition matrix with all permitted edges, a preferred return step, and no nonconstant function fixed along its edges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Chain (S : Type*) where
  π : S → ℝ
  P : S → S → ℝ
  pos : ∀ i, 0 < π i
  total : HasSum π 1
  nn : ∀ i j, 0 ≤ P i j
  row : ∀ i, HasSum (P i) 1
  balance : ∀ i j, π i * P i j = π j * P j i
  rigid : ∀ f : S → Prop, (∀ i j, 0 < P i j → (f i ↔ f j)) → ∀ i j, f i ↔ f j

def Chain.iid (π : S → ℝ) (pos : ∀ i, 0 < π i) (h : HasSum π 1) : Chain S where
  π := π
  P _ := π
  pos := pos
  total := h
  nn _ j := (pos j).le
  row _ := h
  balance _ _ := mul_comm _ _
  rigid _ law i j := law i j (pos j)

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

def flow (i j : ℕ) := w.off i j + if j = i then w.π i - (∑' k, w.off i k) else 0

theorem flow_symm (i j : ℕ) : w.flow i j = w.flow j i := by
  by_cases h : i = j
  · rw [h]
  rw [flow,flow,if_neg (Ne.symm h),if_neg h,w.symmetry]

theorem flow_nn (i j : ℕ) : 0 ≤ w.flow i j :=
  add_nonneg (w.nonnegative _ _) (ite_nonneg (sub_nonneg.mpr (w.deficit i).le) le_rfl)

theorem flow_row (i : ℕ) : HasSum (w.flow i) (w.π i) := by
  have h := (w.off_summable i).hasSum.add (hasSum_ite_eq i (w.π i - (∑' k, w.off i k)))
  rw [add_sub_cancel] at h
  exact h

theorem flow_edge (i j : ℕ) : 0 < w.flow i j ↔ t.edge i j := by
  by_cases h : i = j
  · subst j
    rw [flow,w.self,if_pos rfl,zero_add]
    exact iff_of_true (sub_pos.mpr (w.deficit i)) (t.refl i)
  rw [flow,if_neg (Ne.symm h),add_zero,w.off_edge h]

def jump (i j : ℕ) := w.flow i j / w.π i

theorem jump_edge (i j : ℕ) : 0 < w.jump i j ↔ t.edge i j := by
  rw [jump,lt_div_iff₀ (w.pos i),zero_mul,w.flow_edge]

theorem jump_parent (i : ℕ) : w.jump (i+1) (t.up (i+1)) = 1 - t.error n (i+1) := by
  have h := Nat.lt_succ_of_le (t.shorter i)
  rw [jump,flow,w.off_lower h,if_neg h.ne,add_zero,downFlow,if_pos rfl,parentFlow,
    mul_div_cancel_right₀ _ (w.pos _).ne']

theorem jump_home : 1 - t.error n 0 ≤ w.jump 0 0 := by
  have h := w.choice.root_large w.tiny
  change 3/4 ≤ w.π 0 at h
  rw [jump,flow,w.self,if_pos rfl,zero_add,le_div_iff₀ (w.pos 0)]
  nlinarith only [w.at_root,w.loop,t.error_pos n 0,
    mul_le_mul_of_nonneg_left h (t.error_pos n 0).le]

theorem prefers (i : ℕ) : 1 - t.error n i ≤ w.jump i (t.up i) := by
  cases i with
  | zero => rw [t.root]; exact w.jump_home
  | succ j => exact (w.jump_parent j).ge

def chain : Chain ℕ where
  π := w.π
  P := w.jump
  pos := w.pos
  total := w.choice.normalized ▸ w.choice.series.hasSum
  nn i j := div_nonneg (w.flow_nn _ _) (w.pos i).le
  row i := by
    have h := (w.flow_row i).div_const (w.π i)
    rw [div_self (w.pos i).ne'] at h
    exact h
  balance i j := by
    rw [jump,jump,mul_div_cancel₀ _ (w.pos i).ne',mul_div_cancel₀ _ (w.pos j).ne',w.flow_symm]
  rigid := by
    intro f h i j
    have e (k : ℕ) : f k ↔ f 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        cases k with
        | zero => rfl
        | succ m =>
          exact (h _ _ ((w.jump_edge _ _).mpr (t.attached _))).trans
            (ih _ (Nat.lt_succ_of_le (t.shorter m)))
    exact (e i).trans (e j).symm

end Weights

end CutOverlaps.History.Tail
end

/-! Splitting off the leading independent randomization tape. The input alphabet may itself be an infinite product. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tape
variable (ν : Measure X) [IsProbabilityMeasure ν]

def law := Measure.infinitePi (fun _ : ℕ => ν)
instance prob : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

def prepend (z : X × (ℕ → X)) : ℕ → X
  | 0 => z.1
  | k+1 => z.2 k

def drop (x : ℕ → X) := fun k => x (k+1)
def split (x : ℕ → X) := (x 0,drop x)

theorem drop_m : Measurable (drop : (ℕ → X) → _) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem prepend_m : Measurable (prepend : X × (ℕ → X) → _) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

theorem split_m : Measurable (split : (ℕ → X) → _) :=
  (measurable_pi_apply _).prodMk drop_m

theorem build : (ν.prod (law ν)).map prepend = law ν := by
  apply Measure.eq_infinitePi
  intro s t ht
  let H := if 0 ∈ s then t 0 else Set.univ
  let T := (s.erase 0).image Nat.pred
  let D (i : ℕ) := t (i+1)
  have e : prepend ⁻¹' (s : Set ℕ).pi t = H ×ˢ (T : Set ℕ).pi D := by
    ext z
    constructor
    · intro hz
      change ∀ i ∈ s, prepend z i ∈ t i at hz
      constructor
      · unfold H
        split
        · exact hz 0 (by assumption)
        exact Set.mem_univ _
      · intro i hi
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
        cases k with
        | zero => exact (ne rfl).elim
        | succ a => exact hz (a+1) mem
    · rintro ⟨a,b⟩
      intro i hi
      cases i with
      | zero => simpa only [H,if_pos (show 0 ∈ s from hi)] using a
      | succ k => exact b k (Finset.mem_image.mpr
          ⟨k+1,Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _,hi⟩,rfl⟩)
  rw [Measure.map_apply prepend_m (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),e,
    Measure.prod_prod,law,Measure.infinitePi_pi _ (fun i _ => ht _)]
  have inj : InjOn Nat.pred (↑(s.erase 0) : Set ℕ) := by
    intro i hi j hj eq
    have a := (Finset.mem_erase.mp hi).1
    have b := (Finset.mem_erase.mp hj).1
    exact (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero a)).symm.trans
      ((congrArg Nat.succ eq).trans (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero b)))
  have v : ∏ i ∈ T, ν (D i) = ∏ i ∈ s.erase 0, ν (t i) := by
    unfold T
    rw [Finset.prod_image inj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h : i.pred + 1 = i := Nat.succ_pred_eq_of_pos
      (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)
    dsimp only [D]
    rw [h]
  rw [v]
  by_cases h : 0 ∈ s
  · rw [show H = t 0 from if_pos h,Finset.mul_prod_erase _ (fun i => ν (t i)) h]
  rw [show H = Set.univ from if_neg h,measure_univ,one_mul,Finset.erase_eq_of_notMem h]

theorem separate : (law ν).map split = ν.prod (law ν) := by
  have e : (split ∘ prepend : X × (ℕ → X) → _) = id := rfl
  conv_lhs => rw [←build ν,Measure.map_map split_m prepend_m,e,Measure.map_id]

end Tape

end CutOverlaps.History.Tail
end

/-! Calculation rules for countable randomization and independent products, used to recut the chain at the next edge. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def blend (p : S → ℝ) (m : S → Measure X) :=
  Measure.sum (fun i => ENNReal.ofReal (p i) • m i)

theorem blend_apply (p : S → ℝ) (m : S → Measure X) {A : Set X} (h : MeasurableSet A) :
    blend p m A = ∑' i, ENNReal.ofReal (p i) * m i A := by
  simp only [blend,Measure.sum_apply _ h,Measure.smul_apply,smul_eq_mul]

theorem blend_prob {p : S → ℝ} {m : S → Measure X} [∀ i, IsProbabilityMeasure (m i)]
    (pos : ∀ i, 0 ≤ p i) (total : HasSum p 1) : IsProbabilityMeasure (blend p m) where
  measure_univ := by
    simp only [blend_apply _ _ MeasurableSet.univ,measure_univ,mul_one,
      ←ENNReal.ofReal_tsum_of_nonneg pos total.summable,total.tsum_eq,ENNReal.ofReal_one]

theorem blend_map (p : S → ℝ) (m : S → Measure X) {f : X → Y} (hf : Measurable f) :
    (blend p m).map f = blend p (fun i => (m i).map f) := by
  simp only [blend,Measure.map_sum hf.aemeasurable,Measure.map_smul]

theorem blend_ae [Countable S] {p : S → ℝ} {m : S → Measure X} {P : X → Prop}
    (pos : ∀ i, 0 < p i) :
    (∀ᵐ x ∂blend p m, P x) ↔ ∀ i, ∀ᵐ x ∂m i, P x := by
  rw [blend,Measure.ae_sum_iff]
  exact forall_congr' (fun i => Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr
    (pos i)).ne')

theorem blend_prod (p : S → ℝ) (m : S → Measure X) (ν : Measure Y) [SFinite ν] :
    (blend p m).prod ν = blend p (fun i => (m i).prod ν) := by
  ext W hW
  rw [Measure.prod_apply hW,blend,lintegral_sum_measure,blend_apply _ _ hW]
  simp only [lintegral_smul_measure,smul_eq_mul,Measure.prod_apply hW]

theorem prod_blend [Countable S] (p : S → ℝ) (m : S → Measure Y)
    [∀ i, SFinite (m i)] (ν : Measure X) [SFinite ν] :
    ν.prod (blend p m) = blend p (fun i => ν.prod (m i)) := by
  haveI : SFinite (blend p m) := by unfold blend; infer_instance
  rw [←Measure.prod_swap (μ := blend p m),blend_prod,blend_map _ _ measurable_swap]
  simp only [Measure.prod_swap]

theorem blend_flip {p : S → ℝ} {P : S → S → ℝ} (m : S → S → Measure X)
    (pos : ∀ i, 0 ≤ p i) (balance : ∀ i j, p i * P i j = p j * P j i) :
    blend p (fun i => blend (P i) (m i)) =
      blend p (fun i => blend (P i) (fun j => m j i)) := by
  ext W hW
  simp only [blend_apply _ _ hW,←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun i => tsum_congr (fun j => by
    rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (pos _),←ENNReal.ofReal_mul (pos _),balance]))

variable [MeasurableSpace S]

def atoms (f : S → ℝ) : Measure S := blend f Measure.dirac

theorem atoms_one [MeasurableSingletonClass S] (f : S → ℝ) (i : S) :
    atoms f {i} = ENNReal.ofReal (f i) := by
  rw [atoms,blend_apply _ _ (measurableSet_singleton _),tsum_eq_single i]
  · rw [Measure.dirac_apply_of_mem (mem_singleton i),mul_one]
  intro j ne
  simp [ne]

end CutOverlaps.History.Tail
end

/-! Simultaneously sample one transition for each starting state. A fresh independent array is used at each successive time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Seed (S : Type*) := ℕ → S → S

def push (i : S) (x : ℕ → S) := Tape.prepend (i,x)

def walk (i : S) (u : Seed S) : ℕ → S
  | 0 => u 0 i
  | k+1 => u (k+1) (walk i u k)

theorem walk_push (i : S) (v : S → S) (u : Seed S) :
    walk i (Tape.prepend (v,u)) = push (v i) (walk (v i) u) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,ih]
    cases k <;> rfl

variable [MeasurableSpace S]

theorem push_m (i : S) : Measurable (push i) :=
  Tape.prepend_m.comp (measurable_const.prodMk measurable_id)

variable [MeasurableSingletonClass S] [Countable S]

theorem select_m : Measurable (fun z : (S → S) × S => z.1 z.2) :=
  measurable_from_prod_countable_left (fun i => measurable_pi_apply i)

theorem walk_m (i : S) : Measurable (walk i) := by
  apply measurable_pi_lambda
  intro k
  induction k with
  | zero => exact (measurable_pi_apply i).comp (measurable_pi_apply 0)
  | succ k ih => exact select_m.comp ((measurable_pi_apply (k+1)).prodMk ih)

namespace Chain
variable (p : Chain S)

abbrev draw (i : S) := atoms (p.P i)
instance draw_prob (i : S) : IsProbabilityMeasure (p.draw i) := blend_prob (p.nn _) (p.row _)

def array := Measure.infinitePi p.draw
instance array_prob : IsProbabilityMeasure p.array := by unfold array; infer_instance
abbrev seed := Tape.law p.array

def ray (i : S) := p.seed.map (walk i)
instance ray_prob (i : S) : IsProbabilityMeasure (p.ray i) :=
  Measure.isProbabilityMeasure_map (walk_m i).aemeasurable

omit [MeasurableSingletonClass S] [Countable S] in
theorem pick (i : S) : p.array.map (fun v => v i) = p.draw i :=
  Measure.infinitePi_map_eval p.draw i

omit [MeasurableSingletonClass S] [Countable S] in
theorem first (i : S) :
    (p.array.prod p.seed).map (fun z => (z.1 i,z.2)) = (p.draw i).prod p.seed := by
  simpa only [Prod.map_def,Measure.map_id,p.pick] using
    (Measure.map_prod_map p.array p.seed (measurable_pi_apply i) measurable_id).symm

theorem next (i : S) :
    p.ray i = blend (p.P i) (fun j => (p.ray j).map (push j)) := by
  let step : S × Seed S → ℕ → S := fun z => push z.1 (walk z.1 z.2)
  have ms : Measurable step := measurable_from_prod_countable_right
    (fun j => (push_m j).comp (walk_m j))
  have e : (walk i ∘ Tape.prepend) = step ∘ (fun z : (S → S) × Seed S => (z.1 i,z.2)) :=
    funext (fun z => walk_push i z.1 z.2)
  unfold ray seed
  conv_lhs => rw [←Tape.build p.array,Measure.map_map (walk_m _) Tape.prepend_m,e]
  rw [←Measure.map_map ms ((measurable_fst.eval (a := i)).prodMk measurable_snd),p.first]
  rw [draw,atoms,blend_prod,blend_map _ _ ms]
  simp only [Measure.dirac_prod,Measure.map_map ms measurable_prodMk_left,
    Measure.map_map (push_m _) (walk_m _)]
  rfl

end Chain

end CutOverlaps.History.Tail
end

/-! Sew two independent rays at a fixed state. Moving the cut one step exposes a single reversible transition. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts

def stitch (i : S) (z : Stream S × Stream S) := sew (z.1,push i z.2)

def edge (i j : S) (z : Stream S × Stream S) := stitch i (z.1,push j z.2)

theorem recut (i j : S) (z : Stream S × Stream S) :
    shift 1 (edge i j z) = stitch j (push i z.1,z.2) := by
  ext k
  change sew (z.1,push i (push j z.2)) (k+1) = sew (push i z.1,push j z.2) k
  rcases lt_trichotomy k (-1) with h | eq | h
  · rw [sew,if_pos (by omega),sew,if_pos (by omega),
      show (-k-1).toNat = (-(k+1)-1).toNat + 1 by omega]
    rfl
  · subst k
    rfl
  rw [sew,if_neg (by omega),sew,if_neg (by omega),
    show (k+1).toNat = k.toNat + 1 by omega]
  rfl

theorem stitch_at (i : S) (z : Stream S × Stream S) : stitch i z 0 = i := rfl

theorem stitch_plus (i : S) (z : Stream S × Stream S) (k : ℕ) :
    stitch i z (k+1) = z.2 k := by
  rw [stitch,sew,if_neg (by omega),show (↑k+(1:ℤ)).toNat = k+1 by omega]
  rfl

theorem stitch_minus (i : S) (z : Stream S × Stream S) (k : ℕ) :
    stitch i z (-↑k-1) = z.1 k := by
  rw [stitch,sew,if_pos (by omega),show (-(-(k:ℤ)-1)-1).toNat = k by omega]

variable [MeasurableSpace S]
theorem stitch_m (i : S) : Measurable (stitch i) :=
  sew_m.comp (measurable_fst.prodMk ((push_m _).comp measurable_snd))

theorem edge_m (i j : S) : Measurable (edge i j) :=
  (stitch_m i).comp (measurable_fst.prodMk ((push_m _).comp measurable_snd))

namespace Chain
variable (p : Chain S)

def both (i : S) := (p.ray i).prod (p.ray i)
def pinned (i : S) := (p.both i).map (stitch i)
def link (i j : S) := ((p.ray i).prod (p.ray j)).map (edge i j)
def law := blend p.π p.pinned

variable [MeasurableSingletonClass S] [Countable S]

instance both_prob (i : S) : IsProbabilityMeasure (p.both i) := by unfold both; infer_instance

instance pinned_prob (i : S) : IsProbabilityMeasure (p.pinned i) :=
  Measure.isProbabilityMeasure_map (stitch_m _).aemeasurable

instance link_prob (i j : S) : IsProbabilityMeasure (p.link i j) :=
  Measure.isProbabilityMeasure_map (edge_m _ _).aemeasurable

instance prob : IsProbabilityMeasure p.law := blend_prob (fun i => (p.pos i).le) p.total

theorem expose (i : S) : p.pinned i = blend (p.P i) (p.link i) := by
  rw [pinned,both]
  conv_lhs => rhs; rhs; rw [p.next i]
  rw [prod_blend,blend_map _ _ (stitch_m _)]
  congr 1
  funext j
  rw [show (p.ray i).prod ((p.ray j).map (push j)) =
      ((p.ray i).prod (p.ray j)).map (Prod.map id (push j)) from by
        simpa only [Measure.map_id] using
          (Measure.map_prod_map (p.ray i) (p.ray j) measurable_id (push_m j)),
    Measure.map_map (stitch_m _) (measurable_id.prodMap (push_m _))]
  rfl

theorem expose_past (i : S) : p.pinned i =
    blend (p.P i) (fun j => (p.link j i).map (shift 1)) := by
  rw [pinned,both]
  conv_lhs => rhs; lhs; rw [p.next i]
  rw [blend_prod,blend_map _ _ (stitch_m _)]
  congr 1
  funext j
  rw [show ((p.ray j).map (push j)).prod (p.ray i) =
      ((p.ray j).prod (p.ray i)).map (Prod.map (push j) id) from by
        simpa only [Measure.map_id] using
          (Measure.map_prod_map (p.ray j) (p.ray i) (push_m j) measurable_id),
    Measure.map_map (stitch_m _) ((push_m _).prodMap measurable_id),link,
    Measure.map_map (measurable_shift _) (edge_m _ _)]
  exact congrArg (Measure.map · ((p.ray j).prod (p.ray i))) (funext (fun z => (recut j i z).symm))

theorem stationary : MeasurePreserving (shift 1) p.law p.law := by
  refine ⟨measurable_shift _,?_⟩
  rw [law,blend_map _ _ (measurable_shift _)]
  conv_lhs => rhs; ext i; rw [p.expose i,blend_map _ _ (measurable_shift _)]
  conv_rhs => rhs; ext i; rw [p.expose_past i]
  exact blend_flip (fun i j => (p.link i j).map (shift 1)) (fun i => (p.pos i).le) p.balance

end Chain

end CutOverlaps.History.Tail
end

/-! On a conull set an invariant event is saturated under agreement on either half of a two-sided stationary path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts
open scoped symmDiff
variable {A : Type*} [MeasurableSpace A]
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ] {E : Set (Path A)}

omit [IsProbabilityMeasure μ] in
theorem moves (p : MeasurePreserving (shift 1) μ μ) (j : ℤ) : MeasurePreserving (shift j) μ μ := by
  have forward (n : ℕ) : MeasurePreserving (shift n) μ μ := by
    simpa only [shift_iterate,mul_one] using p.iterate n
  rcases le_total 0 j with h | h
  · simpa only [Int.toNat_of_nonneg h] using forward j.toNat
  have back : MeasurePreserving (shift (-j)) μ μ := by
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr h)] using forward (-j).toNat
  have step := Measure.map_map (measurable_shift j) (measurable_shift (-j)) (μ := μ)
  rw [back.map_eq,←shift_add,neg_add_cancel,shift_zero,Measure.map_id] at step
  exact ⟨measurable_shift j,step⟩

omit [MeasurableSpace A] in
theorem invariant (h : shift 1 ⁻¹' E = E) (j : ℤ) : shift j ⁻¹' E = E := by
  have forward (n : ℕ) : shift n ⁻¹' E = E := by
    induction n with
    | zero => simp only [Nat.cast_zero,shift_zero,preimage_id]
    | succ k ih => rw [Nat.cast_succ,shift_add,preimage_comp,h,ih]
  rcases le_total 0 j with g | g
  · simpa only [Int.toNat_of_nonneg g] using forward j.toNat
  have back : shift (-j) ⁻¹' E = E := by
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr g)] using forward (-j).toNat
  have step := congrArg (fun U => shift j ⁻¹' U) back
  dsimp only at step
  rw [←preimage_comp,←shift_add,add_neg_cancel,shift_zero,preimage_id] at step
  exact step.symm

theorem windows (m : MeasurableSet E) (j : ℕ) :
    ∃ (T : Set (Path A)) (n : ℤ), MeasurableSet T ∧ Window n T ∧
      μ (T ∆ E) ≤ ENNReal.ofReal (share j) := by
  have cover : ∃ D : Set (Set (Path A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => A) ∧ μ (⋃₀ D)ᶜ = 0 := by
    exact ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨T,hT,e⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (cylinder_ring A) cover generateFrom_measurableCylinders.symm m
    (ENNReal.ofReal_pos.mpr (share_pos j))
  obtain ⟨mt,n,win⟩ := cylinder_window hT
  exact ⟨T,n,mt,win,e.le⟩

theorem saturated (p : MeasurePreserving (shift 1) μ μ) (m : MeasurableSet E)
    (h : shift 1 ⁻¹' E = E) :
    ∃ G : Set (Path A), (∀ᵐ x ∂μ, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G,
      ((∀ i < 0, x i = y i) ∨ (∀ i ≥ 0, x i = y i)) → (x ∈ E ↔ y ∈ E) := by
  choose T b mt win squareCost using windows (μ := μ) m
  let good (a : ℕ → ℤ) (x : Path A) := ∀ᶠ j in atTop, shift (a j) x ∈ T j ↔ x ∈ E
  have all (a : ℕ → ℤ) : ∀ᵐ x ∂μ, good a x := by
    have finite : ∑' j, μ (shift (a j) ⁻¹' (T j ∆ E)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (by rw [share_one]; exact ENNReal.one_ne_top)
        (ENNReal.tsum_le_tsum (g := fun j => ENNReal.ofReal (share j)) ?_)
      intro j
      rw [(moves p _).measure_preimage ((mt j).symmDiff m).nullMeasurableSet]
      exact squareCost j
    filter_upwards [ae_eventually_notMem finite] with x hx
    filter_upwards [hx] with j hj
    have e : shift (a j) x ∈ E ↔ x ∈ E := Set.ext_iff.mp (invariant h _) x
    change shift (a j) x ∉ T j ∆ E at hj
    simp only [Set.mem_symmDiff] at hj
    tauto
  let a (j : ℕ) := -b j - 1
  refine ⟨{x | good a x ∧ good b x},(all a).and (all b),?_⟩
  intro x hx y hy eq
  rcases eq with past | future
  · obtain ⟨j,hx',hy'⟩ := (hx.1.and hy.1).exists
    exact hx'.symm.trans ((win j _ _ (fun i _ hi => past (i+a j) (by dsimp [a];omega))).trans hy')
  obtain ⟨j,hx',hy'⟩ := (hx.2.and hy.2).exists
  exact hx'.symm.trans ((win j _ _ (fun i hi _ => future (i+b j) (by omega))).trans hy')

end CutOverlaps.History.Tail
end

/-! A saturated invariant event is constant on every component equivalent to a product of half-path laws. The component need not itself be stationary. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts
open scoped symmDiff
variable {A : Type*} [MeasurableSpace A]
variable {μ : Measure (Path A)} {E : Set (Path A)}

def Across (G E : Set (Path A)) := ∀ x ∈ G, ∀ y ∈ G,
  ((∀ i < 0, x i = y i) ∨ (∀ i ≥ 0, x i = y i)) → (x ∈ E ↔ y ∈ E)

def EquivalentCut (ν : Measure (Path A)) :=
  ∃ l r : Measure (Stream A), IsProbabilityMeasure l ∧ IsProbabilityMeasure r ∧
    ((l.prod r).map sew ≪ ν) ∧ (ν ≪ (l.prod r).map sew)

theorem measurable_iff {α : Type*} [MeasurableSpace α] {E : Set α} (h : MeasurableSet E)
    (P : Prop) : MeasurableSet {x | x ∈ E ↔ P} := by
  by_cases p : P
  · simpa [p] using h
  rw [show {x | x ∈ E ↔ P} = Eᶜ by ext; simp [p]]
  exact h.compl

theorem EquivalentCut.constant (p : EquivalentCut μ) {G : Set (Path A)} (m : MeasurableSet E)
    (h : Across G E) (full : ∀ᵐ x ∂μ, x ∈ G) :
    ∃ P : Prop, ∀ᵐ x ∂μ, x ∈ E ↔ P := by
  obtain ⟨l,r,hl,hr,a,b⟩ := p
  have all : ∀ᵐ z ∂l.prod r, sew z ∈ G := ae_of_ae_map sew_m.aemeasurable (a.ae_le full)
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod all).exists
  obtain ⟨y,hy⟩ := hx.exists
  refine ⟨sew (x,y) ∈ E,b.ae_le ?_⟩
  apply (ae_map_iff sew_m.aemeasurable (measurable_iff m _)).mpr
  have good : ∀ᵐ z ∂l.prod r, sew (x,z.2) ∈ G := Measure.quasiMeasurePreserving_snd.ae hx
  filter_upwards [all,good] with z hz ok
  exact (h _ hz _ ok (Or.inr fun i hi => by simp [sew,not_lt.mpr hi])).trans
    (h _ ok _ hy (Or.inl fun i hi => by simp [sew,hi]))

theorem Tile.equivalent (d : Tile (Stream A) (Stream A)) :
    EquivalentCut (d.joint.map sew) :=
  ⟨d.left,d.right,d.left_prob,d.right_prob,d.reference_joint.map sew_m,
    (withDensity_absolutelyContinuous _ _).map sew_m⟩

namespace Chain
variable [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] (p : Chain S)

theorem equivalent (i : S) : EquivalentCut (p.pinned i) := by
  have h : ((p.ray i).prod ((p.ray i).map (push i))).map sew = p.pinned i := by
    have e := Measure.map_prod_map (p.ray i) (p.ray i) measurable_id (push_m i)
    rw [Measure.map_id] at e
    rw [e,Measure.map_map sew_m (measurable_id.prodMap (push_m _))]
    rfl
  exact ⟨p.ray i,(p.ray i).map (push i),p.ray_prob _,
    Measure.isProbabilityMeasure_map (push_m _).aemeasurable,by rw [h],by rw [h]⟩

end Chain

end CutOverlaps.History.Tail
end

/-! Ergodicity for the two-sided chain and, more generally, for a stationary mixture of equivalent product cuts linked along all positive transitions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts
variable {A : Type*} [MeasurableSpace A]

theorem dominated [Countable S] (m : S → Measure X) {p : S → ℝ} {i : S} (h : 0 < p i) :
    m i ≪ blend p m := by
  intro B hB
  have eq := show Measure.sum (fun i => ENNReal.ofReal (p i) • m i) B = 0 from hB
  rw [Measure.sum_apply_of_countable,ENNReal.tsum_eq_zero] at eq
  have hi := eq i
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hi
  exact hi.resolve_left (ENNReal.ofReal_pos.mpr h).ne'

def Adjacent (ν ξ : Measure (Path A)) :=
  ∃ τ : Measure (Path A), IsProbabilityMeasure τ ∧ τ ≪ ν ∧ τ.map (shift 1) ≪ ξ

namespace Chain
variable (p : Chain S)

theorem reverse {i j : S} (h : 0 < p.P i j) : 0 < p.P j i := by
  have b := (mul_pos (p.pos i) h).trans_eq (p.balance i j)
  exact pos_of_mul_pos_right b (p.pos j).le

variable [Countable S] [Nonempty S]

theorem criterion (m : S → Measure (Path A)) [∀ i, IsProbabilityMeasure (m i)]
    (s : MeasurePreserving (shift 1) (blend p.π m) (blend p.π m))
    (e : ∀ i, EquivalentCut (m i))
    (a : ∀ i j, 0 < p.P i j → Adjacent (m i) (m j)) : Ergodic (shift 1) (blend p.π m) := by
  haveI := blend_prob (m := m) (fun i => (p.pos i).le) p.total
  refine ⟨s,⟨?_⟩⟩
  intro E me inv
  obtain ⟨G,hG,h⟩ := saturated s me inv
  choose C agree using fun i => (e i).constant me h ((dominated m (p.pos i)).ae_le hG)
  have same : ∀ i j, C i ↔ C j := by
    apply p.rigid C
    intro i j hi
    obtain ⟨τ,prob,b,c⟩ := a i j hi
    have x : ∀ᵐ z ∂τ, z ∈ E ↔ C i := b.ae_le (agree i)
    have y : ∀ᵐ z ∂τ, shift 1 z ∈ E ↔ C j :=
      ae_of_ae_map (measurable_shift _).aemeasurable (c.ae_le (agree j))
    obtain ⟨z,hx,hy⟩ := (x.and y).exists
    exact hx.symm.trans (((Set.ext_iff.mp inv z).symm).trans hy)
  let i : S := Classical.arbitrary S
  have total : ∀ᵐ z ∂blend p.π m, z ∈ E ↔ C i :=
    (blend_ae p.pos).mpr fun j => (agree j).mono fun _ g => g.trans (same j i)
  apply eventuallyConst_set.mpr
  by_cases yes : C i
  · exact Or.inl (total.mono fun _ g => g.mpr yes)
  exact Or.inr (total.mono fun _ g => mt g.mp yes)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Nonempty S] in
theorem adjacent (i j : S) (h : 0 < p.P i j) :
    Adjacent (p.pinned i) (p.pinned j) := by
  refine ⟨p.link i j,p.link_prob _ _,?_,?_⟩
  · rw [p.expose]
    exact dominated (p := p.P i) (i := j) (p.link i) h
  rw [p.expose_past]
  exact dominated (p := p.P j) (i := i) (fun k => (p.link k j).map (shift 1)) (p.reverse h)

theorem ergodic : Ergodic (shift 1) p.law :=
  p.criterion p.pinned p.stationary p.equivalent p.adjacent

end Chain

end CutOverlaps.History.Tail
end
