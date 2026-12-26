import CutOverlaps.BorderRecordChain
import CutOverlaps.JunctionErgodicity

/-! Ordinary finite entropy in nats, including its product formula and the uniform upper bound for the positive laws used here. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable {I K : Type*} [Fintype I] [Fintype K]

def fee (f : I → ℝ) := ∑ i, Real.negMulLog (f i)

theorem fee_bits (f : I → ℝ) :
    (∑ i, f i * bits (f i)) * Real.log 2 = fee f := by
  rw [Finset.sum_mul,fee]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bits,Real.negMulLog_def,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne']
  ring

theorem fee_joint {f : I → ℝ} {g : K → ℝ} (s : ∑ i, f i = 1) (t : ∑ j, g j = 1) :
    fee (fun z : I × K => f z.1 * g z.2) = fee f + fee g := by
  rw [fee,Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul,Finset.sum_add_distrib,←Finset.sum_mul,
    ←Finset.mul_sum,s,t,one_mul]
  rfl

theorem fee_nn {f : I → ℝ} (p : ∀ i, 0 < f i) (s : ∑ i, f i = 1) : 0 ≤ fee f := by
  refine Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (p i).le ?_)
  exact (Finset.single_le_sum (f := f) (fun j _ => (p j).le) (Finset.mem_univ i)).trans_eq s

theorem fee_lt_atom {x m : ℝ} (px : 0 < x) (pm : 0 < m) :
    Real.negMulLog x ≤ x * Real.log m + (1/m - x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr pm) px)
  rw [Real.log_div (one_div_pos.mpr pm).ne' px.ne',one_div,Real.log_inv] at h
  have k := mul_le_mul_of_nonneg_right h px.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ px.ne',one_mul] at k
  rw [Real.negMulLog_def,one_div]
  linarith

theorem fee_max [Nonempty I] {f : I → ℝ} (p : ∀ i, 0 < f i) (s : ∑ i, f i = 1) :
    fee f ≤ Real.log (Fintype.card I) := by
  have m : 0 < (Fintype.card I:ℝ) := by positivity
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => fee_lt_atom (p i) m)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,s,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ m.ne',sub_self,add_zero,one_mul]

end Record

end CutOverlaps.History.Tail
end

/-! A one-sided observation function forgetting all random tables. Its digit coordinates recover the hidden boundary state and the record at time zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

def initial (x : Stream (Token N quiet)) := state (tables x)
def emit (x : Stream (Token N quiet)) : Letter N R :=
  label (initial (Tape.drop x)) (offer (initial (Tape.drop x)) (x 0))

def view (x : Stream (Token N quiet)) : Stream (Letter N R) :=
  fun n => emit (fun i => x (i+n))

def fromCodes (y : Stream (Code N)) : Node N quiet := estimate (fun n => raw (y n))

def inferState (y : Stream (Letter N R)) : Node N quiet := fromCodes (fun i => (y i).1)

def recordAt (quiet : R) (y : Stream (Code N)) : R :=
  say (fromCodes (quiet := quiet) (Tape.drop y)) (raw (y 0))

theorem initial_m : Measurable (initial (N := N) (quiet := quiet)) :=
  state_m.comp tables_m

theorem codes_m : Measurable (fromCodes (N := N) (quiet := quiet)) :=
  estimate_m.comp (measurable_pi_lambda _ (fun i =>
    (measurable_of_countable raw).comp (measurable_pi_apply i)))

theorem view_digits (x : Stream (Token N quiet)) :
    (fun i => raw (view x i).1) = expose (tables x) := by
  funext n
  simp only [raw,view,emit,label,Equiv.symm_apply_apply,offer,expose,tables,initial,
    zero_add]
  have e : Tape.drop (fun i => x (i+n)) = (fun i => x (i+(n+1))) := by
    funext i
    rw [Tape.drop,Nat.add_assoc,Nat.add_comm 1 n]
  rw [e]
  rfl

theorem recover_state (quiet : R) :
    ∀ᵐ x ∂p.noise b quiet, inferState (view x) = initial x := by
  filter_upwards [(p.tables_law b quiet).quasiMeasurePreserving.ae (p.observe quiet)] with x hx
  change estimate (fun i => raw (view x i).1) = _
  rw [view_digits]
  exact hx

theorem record_eq (quiet : R) : ∀ᵐ x ∂p.noise b quiet,
    (emit x).2 = recordAt quiet (fun i => (view x i).1) := by
  filter_upwards [(forget (p.seed b quiet)).quasiMeasurePreserving.ae
    (p.recover_state b quiet)] with x hx
  have e : Tape.drop (view x) = view (Tape.drop x) := rfl
  change say (initial (Tape.drop x)) (offer (initial (Tape.drop x)) (x 0)).1 =
    say (inferState (quiet := quiet) (Tape.drop (view x))) (raw (emit x).1)
  rw [e,hx]
  simp [raw,emit,label]

variable [MeasurableSpace R]

theorem emit_m : Measurable (emit (N := N) (quiet := quiet)) := by
  have m : Measurable (fun z : Node N quiet × Token N quiet => label z.1 (offer z.1 z.2)) :=
    measurable_from_prod_countable_right (fun s =>
      (measurable_of_countable (label s)).comp (offer_m s))
  exact m.comp ((initial_m.comp Tape.drop_m).prodMk (measurable_pi_apply 0))

theorem view_m : Measurable (view (N := N) (quiet := quiet)) :=
  measurable_pi_lambda _ (fun n => emit_m.comp (measurable_pi_lambda _ (fun i =>
    measurable_pi_apply (i+n))))

theorem infer_m : Measurable (inferState (N := N) (quiet := quiet)) :=
  codes_m.comp (measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i)))

theorem record_m : Measurable (recordAt (N := N) quiet) :=
  (measurable_of_countable (fun z : Node N quiet × Raw N => say z.1 z.2)).comp
    ((codes_m.comp Tape.drop_m).prodMk ((measurable_of_countable raw).comp
      (measurable_pi_apply 0)))

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The past tape, read from the cut towards negative time. A fresh token selects a positive-probability offer for every state. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

def run : Node N quiet → Stream (Token N quiet) → Stream (Letter N R)
  | s, x, 0 => label s (offer s (x 0))
  | s, x, n+1 => run (go s (x 0).1) (Tape.drop x) n

theorem run_unfold (s : Node N quiet) (x : Stream (Token N quiet)) :
    run s x = push (label s (offer s (x 0))) (run (go s (x 0).1) (Tape.drop x)) := by
  funext n
  cases n <;> rfl

variable [MeasurableSpace R]

theorem run_m (s : Node N quiet) : Measurable (run s) := by
  apply measurable_pi_lambda
  intro n
  induction n generalizing s with
  | zero =>
    exact (measurable_of_countable (label s)).comp ((offer_m s).comp (measurable_pi_apply 0))
  | succ n ih =>
    have m : Measurable (fun z : Node N quiet × Stream (Token N quiet) => run z.1 z.2 n) :=
      measurable_from_prod_countable_right (fun t => ih t)
    exact m.comp ((go_m (s := fun _ => s) measurable_const
      (measurable_fst.comp (measurable_pi_apply 0))).prodMk Tape.drop_m)

def lane (s : Node N quiet) := (p.noise b quiet).map (run s)

instance lane_prob (s : Node N quiet) : IsProbabilityMeasure (p.lane b s) :=
  Measure.isProbabilityMeasure_map (run_m s).aemeasurable

def arm (s : Node N quiet) (z : Offer N) :=
  (p.lane b (step s z.1)).map (push (label s z))

instance arm_prob (s : Node N quiet) (z : Offer N) : IsProbabilityMeasure (p.arm b s z) :=
  Measure.isProbabilityMeasure_map (push_m _).aemeasurable

theorem lane_split (s : Node N quiet) : p.lane b s = blend (p.price b s) (p.arm b s) := by
  let h := fun z : Offer N × Stream (Token N quiet) =>
    push (label s z.1) (run (step s z.1.1) z.2)
  have mh : Measurable h :=
    measurable_from_prod_countable_right (fun z => (push_m (label s z)).comp (run_m (step s z.1)))
  have e : run s ∘ Tape.prepend = h ∘ Prod.map (offer s) id :=
    funext (fun z => run_unfold s (Tape.prepend z))
  unfold lane noise
  conv_lhs => rw [←Tape.build,Measure.map_map (run_m _) Tape.prepend_m,e,
    ←Measure.map_map mh ((offer_m _).prodMap measurable_id),
    ←Measure.map_prod_map _ _ (offer_m _) measurable_id,Measure.map_id,p.offer_law,
    bid,atoms,blend_prod,blend_map _ _ mh]
  congr 1
  funext z
  rw [Measure.dirac_prod,Measure.map_map mh measurable_prodMk_left,arm,lane,
    Measure.map_map (push_m _) (run_m _)]
  rfl

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The repeated reserved digit, with a fixed bit, erases a finite family of states while emitting the quiet record at every position. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R]

def glyph (quiet : R) : Letter N R := (pack N (star,0),quiet)

def bridge (quiet : R) : ℕ → Measure (Stream (Letter N R))
  | 0 => p.lane b (home : Node N quiet)
  | n+1 => (bridge quiet n).map (push (glyph quiet))

instance bridge_prob (n : ℕ) : IsProbabilityMeasure (p.bridge b quiet n) := by
  induction n with
  | zero => exact p.lane_prob _ _
  | succ n ih =>
    rw [bridge]
    exact Measure.isProbabilityMeasure_map (push_m _).aemeasurable

def credit : ℕ → Node N quiet → ℝ
  | 0, _ => 1
  | n+1, s => p.price b s (star,0) * credit n (step s star)

omit [MeasurableSpace R] in
theorem credit_pos (n : ℕ) (s : Node N quiet) : 0 < p.credit b n s := by
  induction n generalizing s with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (p.price_pos _ _ _) (ih _)

theorem bridge_dom (n : ℕ) (s : Node N quiet) (h : s = home ∨ depth s < n) :
    ENNReal.ofReal (p.credit b n s) • p.bridge b quiet n ≤ p.lane b s := by
  induction n generalizing s with
  | zero =>
    have e : s = home := h.resolve_right (Nat.not_lt_zero _)
    rw [e,credit,bridge,ENNReal.ofReal_one,one_smul]
  | succ n ih =>
    have valid : step s star = home ∨ depth (step s star) < n := by
      rcases h with rfl | l
      · exact .inl rfl
      rcases step_star s with e | d
      · exact .inl e
      exact .inr (by omega)
    have label_eq : label s (star,0) = glyph quiet := by simp [label,glyph,say_star]
    refine Measure.le_iff.mpr fun U hU => ?_
    rw [p.lane_split,blend_apply _ _ hU]
    refine le_trans ?_ (ENNReal.le_tsum (star,0))
    rw [Measure.smul_apply,smul_eq_mul,credit,ENNReal.ofReal_mul (p.price_pos _ _ _).le,
      mul_assoc,bridge,arm,label_eq,Measure.map_apply (push_m _) hU,
      Measure.map_apply (push_m _) hU]
    exact mul_le_mul_right (ih _ valid _) _

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Conditional block masses for any observation retaining the digit. This includes both the joint block and the digit block. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R] [MeasurableSingletonClass R]

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]

def port (a : Letter N R → I) (x : Stream (Letter N R)) (n : ℕ) :=
  (fun y => a ∘ y) ⁻¹' front (a ∘ x) n

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [NeZero N] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem port_zero (a : Letter N R → I) (x : Stream (Letter N R)) : port a x 0 = univ :=
  by rw [port,front_zero,preimage_univ]

omit [NeZero N] in
theorem port_m (a : Letter N R → I) (x : Stream (Letter N R)) (n : ℕ) :
    MeasurableSet (port a x n) :=
  (measurable_pi_lambda (fun y => a ∘ y) (fun i =>
    (measurable_of_countable a).comp (measurable_pi_apply i))) (front_m _ _)

theorem front_price (a : Letter N R → I) (faithful : ∀ x y, a x = a y → x.1 = y.1)
    (s : Node N quiet) (z : Offer N) (x : Stream (Letter N R)) (n : ℕ) :
    p.lane b s (port a (push (label s z) x) (n+1)) =
      ENNReal.ofReal (p.price b s z) * p.lane b (step s z.1) (port a x n) := by
  have h (u : Letter N R) (y : Stream (Letter N R)) : a ∘ push u y = push (a u) (a ∘ y) := by
    funext i
    cases i <;> rfl
  have one (w : Offer N) : push (label s w) ⁻¹' port a (push (label s z) x) (n+1) =
      if w = z then port a x n else ∅ := by
    rw [port,←preimage_comp,h]
    have eq : ((fun y => a ∘ y) ∘ push (label s w)) =
        push (a (label s w)) ∘ (fun y => a ∘ y) := funext (h _)
    rw [eq,preimage_comp,front_step,show push (a (label s z)) (a ∘ x) 0 = a (label s z) from rfl]
    by_cases e : w = z
    · subst w; rw [if_pos rfl,if_pos rfl]; rfl
    have ne : a (label s w) ≠ a (label s z) :=
      fun m => e ((pack N).injective (faithful _ _ m))
    rw [if_neg ne,if_neg e,preimage_empty]
  rw [p.lane_split,blend_apply _ _ (port_m _ _ _),tsum_eq_single z]
  · rw [arm,Measure.map_apply (push_m _) (port_m _ _ _),one,if_pos rfl]
  intro w hw
  rw [arm,Measure.map_apply (push_m _) (port_m _ _ _),one,if_neg hw,measure_empty,mul_zero]

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! A stationary factor on the original two-sided path, with simultaneous recovery at all integer times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

def stem (k : ℤ) (x : Path X) (i : ℕ) := x (k+i)

theorem stem_m (k : ℤ) : Measurable (stem (X := X) k) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem stem_law (ν : Measure X) [IsProbabilityMeasure ν] (k : ℤ) :
    MeasurePreserving (stem k) (Line.independent ν) (Tape.law ν) :=
  ⟨stem_m k,restrict_line ν (f := fun i => k+i) (fun _ _ h => by dsimp only at h; omega)⟩

def display (x : Path (Token N quiet)) : Path (Letter N R) := fun k => emit (stem k x)

theorem display_move (k : ℤ) : Function.Semiconj (display (N := N) (quiet := quiet))
    (shift k) (shift k) := by
  intro x
  funext j
  apply congrArg emit
  funext i
  simp only [stem,shift]
  congr 1
  ring

theorem display_future (x : Path (Token N quiet)) (k : ℤ) :
    stem k (display x) = view (stem k x) := by
  funext n
  apply congrArg emit
  funext i
  change x (k+n+i) = x (k+((i+n:ℕ):ℤ))
  congr 1
  omega

theorem display_allowed (x : Path (Token N quiet)) (k : ℤ) :
    legal quiet (gate N) (display x k) := lawful _ _

abbrev source (quiet : R) := Line.independent (p.seed b quiet)

theorem display_read (quiet : R) : ∀ᵐ x ∂p.source b quiet, ∀ k : ℤ,
    (display x k).2 = recordAt quiet (fun i => (display x (k+i)).1) := by
  rw [ae_all_iff]
  intro k
  filter_upwards [(stem_law (p.seed b quiet) k).quasiMeasurePreserving.ae
    (p.record_eq b quiet)] with x hx
  change _ = recordAt quiet (fun i => (stem k (display x) i).1)
  rw [display_future]
  exact hx

variable [MeasurableSpace R]

theorem display_m : Measurable (display (N := N) (quiet := quiet)) :=
  measurable_pi_lambda _ (fun k => emit_m.comp (stem_m k))

def process (quiet : R) := (p.source b quiet).map display

instance process_prob : IsProbabilityMeasure (p.process b quiet) :=
  Measure.isProbabilityMeasure_map display_m.aemeasurable

theorem iid_map (quiet : R) : MeasurePreserving display (p.source b quiet) (p.process b quiet) :=
  ⟨display_m,rfl⟩

theorem ergodic (quiet : R) : Ergodic (shift 1) (p.process b quiet) :=
  (p.iid_map b quiet).ergodic_of_ergodic_semiconj
    ((Line.bernoulli (p.seed b quiet)).ergodic one_ne_zero) (measurable_shift _) (display_move _)

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! A loaded reading state realizes an arbitrary legal finite history. The common erased block used for many future rows is different and does not require a prescribed initial state. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R] [MeasurableSingletonClass R]

theorem loaded (n : ℕ) (x : Stream (Letter N R))
    (h : ∀ i < n, legal quiet (gate N) (x i)) :
    ∃ w : List (Request N quiet), 0 < p.lane b (.read w) (front x n) := by
  induction n generalizing x with
  | zero =>
    refine ⟨[],?_⟩
    rw [front_zero,measure_univ]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (Tape.drop x) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    let u := want (x 0) (h 0 (Nat.succ_pos n))
    let z := (pack N).symm (x 0).1
    refine ⟨u :: w,?_⟩
    have a := p.front_price b (I := Letter N R) id (fun _ _ e => congrArg Prod.fst e)
      (.read (u :: w)) z (Tape.drop x) n
    have eq : push (label (.read (u :: w)) z) (Tape.drop x) = x := by
      funext k
      cases k with
      | zero => exact fulfill (x 0) _ w
      | succ k => rfl
    rw [eq,show step (.read (u :: w)) z.1 = .read w from consume _ _ _] at a
    exact lt_of_lt_of_eq (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (p.price_pos b (.read (u :: w)) z)).ne' hw.ne') a.symm

theorem realized (n : ℕ) (s : Node N quiet) (u : Stream (Token N quiet))
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    (a : Letter N R → I) (faithful : ∀ x y, a x = a y → x.1 = y.1) :
    0 < p.lane b s (port a (run s u) n) := by
  induction n generalizing s u with
  | zero => rw [port_zero,measure_univ]; exact zero_lt_one
  | succ n ih =>
    rw [run_unfold,p.front_price b a faithful]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (p.price_pos _ _ _)).ne' (ih _ _).ne'

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! The two-sided output at a cut consists of the past run from the recovered future state and the future view. This pathwise version works simultaneously for every shifted cut. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

def older (k : ℤ) (x : Path X) (i : ℕ) := x (k-i-1)

omit [MeasurableSpace X] in
theorem stem_drop (k : ℤ) (x : Path X) : Tape.drop (stem (k-1) x) = stem k x := by
  funext i
  change x (k-1+((i+1:ℕ):ℤ)) = x (k+i)
  congr 1
  omega

omit [MeasurableSpace X] in
theorem first_older (k : ℤ) (x : Path X) : older k x 0 = x (k-1) := by
  simp [older]

omit [MeasurableSpace X] in
theorem drop_older (k : ℤ) (x : Path X) : Tape.drop (older k x) = older (k-1) x := by
  funext i
  change x (k-((i+1:ℕ):ℤ)-1) = x (k-1-i-1)
  congr 1
  omega

theorem evolve_line (quiet : R) : ∀ᵐ x ∂p.source b quiet, ∀ k : ℤ,
    initial (stem (k-1) x) = go (initial (stem k x)) (x (k-1)).1 := by
  rw [ae_all_iff]
  intro k
  filter_upwards [(stem_law (p.seed b quiet) (k-1)).quasiMeasurePreserving.ae
    ((p.tables_law b quiet).quasiMeasurePreserving.ae (p.recurse quiet))] with x hx
  change initial (stem (k-1) x) =
    go (initial (Tape.drop (stem (k-1) x))) (stem (k-1) x 0).1 at hx
  simpa only [stem_drop,show stem (k-1) x 0 = x (k-1) by simp [stem]] using hx

theorem backward (quiet : R) : ∀ᵐ x ∂p.source b quiet, ∀ k : ℤ,
    older k (display x) = run (initial (stem k x)) (older k x) := by
  filter_upwards [p.evolve_line b quiet] with x hx k
  funext n
  induction n generalizing k with
  | zero =>
    rw [first_older,run,first_older]
    change emit (stem (k-1) x) = _
    rw [emit,stem_drop,show stem (k-1) x 0 = x (k-1) by simp [stem]]
  | succ n ih =>
    rw [run,drop_older,first_older,←hx,←ih]
    exact congrFun (drop_older k (display x)) n

theorem left_split (quiet : R) : ∀ᵐ x ∂p.source b quiet,
    past (display x) = run (initial (Junction.future x)) (past x) := by
  have e {A : Type u} (x : Path A) : older 0 x = past x := by
    funext i
    change x (0-i-1) = x (-↑i-1)
    rw [zero_sub]
  filter_upwards [p.backward b quiet] with x hx
  have h := hx 0
  rw [e,e] at h
  exact h

theorem right_split (x : Path (Token N quiet)) :
    Junction.future (display x) = view (Junction.future x) := display_future x 0

end Plan

end Record

end CutOverlaps.History.Tail
end

/-! Identification of the actual half-line marginals. The past is a countable mixture of the runs and the future is the iid image. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

namespace Plan
variable (p : Plan N)

variable [Fintype R]
variable (b : Coin)

variable [MeasurableSpace R]

open CommonStates.Process

omit [MeasurableSpace R] in
theorem initial_law (quiet : R) : (p.noise b quiet).map initial = p.steady quiet := by
  change (p.noise b quiet).map (state ∘ tables) = _
  rw [←Measure.map_map state_m tables_m,(p.tables_law b quiet).map_eq]
  rfl

def pairMap (z : Stream (Token N quiet) × Stream (Token N quiet)) : Pair N R :=
  (run (initial z.2) z.1,view z.2)

theorem run_pair_m : Measurable (fun z : Node N quiet × Stream (Token N quiet) =>
    run z.1 z.2) := measurable_from_prod_countable_right (fun s => run_m s)

theorem pairMap_m : Measurable (pairMap (N := N) (quiet := quiet)) :=
  (run_pair_m.comp ((initial_m.comp measurable_snd).prodMk measurable_fst)).prodMk
    (view_m.comp measurable_snd)

def splitLaw (quiet : R) := (p.process b quiet).map (cut 0)
instance splitLaw_prob : IsProbabilityMeasure (p.splitLaw b quiet) :=
  Measure.isProbabilityMeasure_map (m_cut 0).aemeasurable

theorem cut_pair (quiet : R) : p.splitLaw b quiet =
    ((p.noise b quiet).prod (p.noise b quiet)).map pairMap := by
  rw [splitLaw,process,Measure.map_map (m_cut _) display_m]
  have e : cut 0 ∘ display =ᶠ[ae (p.source b quiet)] pairMap ∘ cut 0 := by
    filter_upwards [p.left_split b quiet] with x hx
    exact Prod.ext hx (right_split x)
  rw [Measure.map_congr e,←Measure.map_map pairMap_m (m_cut _),source,independent_cut]

def mixture (quiet : R) := blend (p.mark (quiet := quiet)) (p.lane b)

instance mixture_prob : IsProbabilityMeasure (p.mixture b quiet) :=
  blend_prob p.mark_nn (p.total _)

theorem marginal_past (quiet : R) : (p.splitLaw b quiet).fst = p.mixture b quiet := by
  let ν := p.noise b quiet
  have e : (ν.prod ν).map (fun z => (initial z.2,z.1)) = (p.steady quiet).prod ν := by
    have h := Measure.map_prod_map ν ν initial_m measurable_id
    rw [Measure.map_id,show ν.map initial = _ from p.initial_law b quiet] at h
    rw [h]
    conv_rhs => rw [←Measure.prod_swap (μ := ν) (ν := ν),
      Measure.map_map (initial_m.prodMap measurable_id) measurable_swap]
    rfl
  rw [Measure.fst,p.cut_pair,Measure.map_map measurable_fst pairMap_m]
  change (ν.prod ν).map ((fun z => run z.1 z.2) ∘
    (fun z : Stream (Token N quiet) × Stream (Token N quiet) => (initial z.2,z.1))) = _
  have mm : Measurable (fun z : Stream (Token N quiet) × Stream (Token N quiet) =>
      (initial z.2,z.1)) := ((initial_m.comp measurable_snd).prodMk measurable_fst)
  rw [←Measure.map_map run_pair_m mm,
    e,p.expand,atoms,blend_prod,blend_map _ _ run_pair_m]
  simp only [Measure.dirac_prod,Measure.map_map run_pair_m measurable_prodMk_left]
  rfl

theorem marginal_future (quiet : R) : (p.splitLaw b quiet).snd = (p.noise b quiet).map view := by
  rw [Measure.snd,p.cut_pair,Measure.map_map measurable_snd pairMap_m]
  change ((p.noise b quiet).prod (p.noise b quiet)).map (view ∘ Prod.snd) = _
  rw [←Measure.map_map view_m measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]

end Plan

end Record

end CutOverlaps.History.Tail
end
