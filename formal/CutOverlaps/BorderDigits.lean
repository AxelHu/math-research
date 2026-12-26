import CutOverlaps.BorderRecordScale
import CutOverlaps.JunctionCodings
import CutOverlaps.JunctionErgodicity
import CutOverlaps.JunctionRecutting
import CutOverlaps.JunctionSampling
import Mathlib.Data.Nat.ModEq
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Common alphabets for the integer-boundary example. A nonblank report
contains a nonzero state error and the complete transverse digit. The
observation omits the transverse symbol precisely at a gate code. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

scoped instance optionSpace {X : Type*} : MeasurableSpace (Option X) := ⊤
scoped instance optionPoint {X : Type*} : MeasurableSingletonClass (Option X) :=
  ⟨fun _ => trivial⟩

abbrev Err (m : ℕ) [NeZero m] := {s : Fin m // s ≠ 0}
abbrev R (m k B : ℕ) [NeZero m] := Option (Err m × Fin k × Fin B)
abbrev Noise (m k B : ℕ) := Fin m × Fin k × Fin B
abbrev Letter (m k B N : ℕ) [NeZero m] := Record.Letter N (R m k B)
abbrev A (m k B : ℕ) {N : ℕ} (P : Finset (Record.Code N)) :=
  Fin m × {u : Record.Code N × Option (Noise m k B) // u.1 ∈ P ↔ u.2 = none}

abbrev Data (m k B N J : ℕ) [NeZero m] (ε τ χ : ℝ) (Ω : ℝ → ℝ) :=
  Record.Output (none : R m k B) N J ε τ χ Ω

abbrev Tracks (m k B N : ℕ) [NeZero m] := Path (Letter m k B N) × Path (Noise m k B)

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

def draw (m k B : ℕ) : Measure (Noise m k B) :=
  (Digit.flat m).prod ((Digit.flat k).prod (Digit.flat B))

instance draw_prob : IsProbabilityMeasure (draw m k B) := by unfold draw; infer_instance

def input (p : Law (Letter m k B N)) : Measure (Tracks m k B N) :=
  p.μ.prod (Line.independent (draw m k B))

instance input_prob (p : Law (Letter m k B N)) : IsProbabilityMeasure (input p) := by
  unfold input
  infer_instance

def printed (u : Noise m k B) : R m k B → Noise m k B
  | none => u
  | some (t,j,a) => (u.1+t.val,j,a)

def emit (P : Finset (Record.Code N)) (x : Letter m k B N)
    (u : Noise m k B) (s : Fin m) : A m k B P :=
  (u.1-s,⟨(x.1,if x.1 ∈ P then none else some (printed u x.2)),by simp⟩)

def observe (P : Finset (Record.Code N)) (z : Tracks m k B N) : Path (A m k B P) :=
  fun i => emit P (z.1 i) (z.2 i) (z.2 (i+1)).1

def delta (x : A m k B P) := x.1
def code (x : A m k B P) := x.2.val.1
def payload (x : A m k B P) := x.2.val.2

def correct (P : Finset (Record.Code N)) (x : Letter m k B N) :=
  x.1 ∉ P ∧ x.2 = none

omit [NeZero k] [NeZero B] in
theorem observe_m (P : Finset (Record.Code N)) :
    Measurable (observe (m := m) (k := k) (B := B) P) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have x : Measurable (fun z : Tracks m k B N => z.1 i) :=
    (measurable_pi_apply _).comp measurable_fst
  have u : Measurable (fun z : Tracks m k B N => z.2 i) :=
    (measurable_pi_apply _).comp measurable_snd
  have s : Measurable (fun z : Tracks m k B N => (z.2 (i+1)).1) :=
    ((measurable_pi_apply (X := fun _ : ℤ => Noise m k B) (i+1)).comp
      (measurable_snd (α := Path (Letter m k B N)))).fst
  exact (measurable_of_countable (fun z : Letter m k B N × Noise m k B × Fin m =>
    emit P z.1 z.2.1 z.2.2)).comp (x.prodMk (u.prodMk s))

end CutOverlaps.History.Junction.Border
end

/-! Correct reports have frequency strictly above one half on each half-line.
Only the one-site gate and error probabilities enter the argument. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] {ε τ χ : ℝ} {Ω : ℝ → ℝ}
    {P : Finset (Record.Code N)}

def good (P : Finset (Record.Code N)) : Set (Path (Letter m k B N)) :=
  {x | correct P (x 0)}

theorem good_m (P : Finset (Record.Code N)) :
    MeasurableSet (good (m := m) (k := k) (B := B) P) :=
  (measurable_pi_apply (X := fun _ : ℤ => Letter m k B N) 0) (Set.to_countable {x : Letter m k B N | correct P x}).measurableSet

theorem frequency (o : Data m k B N J ε τ χ Ω) (high : 1/(N:ℝ) + 2*τ < 1/2) :
    1/2 < o.p.μ.real (good o.P) := by
  have small : o.p.μ.real (good o.P)ᶜ ≤
      o.p.μ.real {x | (x 0).1 ∈ o.P} + o.p.μ.real {x | (x 0).2 ≠ none} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    exact or_iff_not_imp_left.mpr fun a h => hx ⟨a,h⟩
  rw [measureReal_compl (good_m _),probReal_univ] at small
  linarith only [small,o.rare,o.gate,high]

theorem frequent (o : Data m k B N J ε τ χ Ω) (high : 1/(N:ℝ) + 2*τ < 1/2) :
    ∀ᵐ x ∂o.p.μ, Often (fun n => correct o.P (x n)) ∧
      Often (fun n => correct o.P (x (-(n:ℤ)-1))) := by
  simpa only [good,shift,mem_setOf_eq,zero_add] using
    often_both o.p.erg (good_m _) (frequency o high)

end CutOverlaps.History.Junction.Border
end

/-! Forward and backward transport of the hidden state along visible
increments. Past streams are indexed starting at time minus one. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N : ℕ} [NeZero m] {P : Finset (Record.Code N)}

def debt (x : Stream (A m k B P)) (n : ℕ) := ∑ i ∈ Finset.range n, delta (x i)

def seen (u : A m k B P) : Fin m := (payload u).elim 0 Prod.fst

theorem debt_m (n : ℕ) :
    Measurable (fun x : Stream (A m k B P) => debt x n) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable delta).comp (measurable_pi_apply i)

theorem transported {r : Letter m k B N} (u : Noise m k B) (s : Fin m)
    (h : correct P r) : seen (emit P r u s) = u.1 := by
  simp [seen,payload,emit,h.1,h.2,printed]

theorem forward (P : Finset (Record.Code N)) (z : Tracks m k B N) (n : ℕ) :
    debt (future (observe P z)) n = (z.2 0).1 - (z.2 n).1 := by
  induction n with
  | zero => simp [debt]
  | succ n ih =>
    rw [debt,Finset.sum_range_succ,←debt,ih,future_at,Nat.cast_succ]
    exact sub_add_sub_cancel _ _ _

theorem backward (P : Finset (Record.Code N)) (z : Tracks m k B N) (n : ℕ) :
    debt (past (observe P z)) n = (z.2 (-(n:ℤ))).1 - (z.2 0).1 := by
  induction n with
  | zero => simp [debt]
  | succ n ih =>
    rw [debt,Finset.sum_range_succ,←debt,ih,add_comm]
    change ((z.2 (-(n:ℤ)-1)).1 - (z.2 (-(n:ℤ)-1+1)).1) + _ = _
    rw [sub_add_cancel,sub_add_sub_cancel,Nat.cast_succ,neg_add,←sub_eq_add_neg]

end CutOverlaps.History.Junction.Border
end

/-! Pair an arbitrary iid generator of the record process with the fresh
noise. The generator need not be countable or have measurable singletons. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pair_mp :
    MeasurePreserving Sharp.zipper ((Line.independent μ).prod (Line.independent ν))
      (Line.independent (μ.prod ν)) := by
  have m : Measurable (Sharp.zipper : Path X × Path Y → _) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply (X := fun _ : ℤ => X) i).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := fun _ : ℤ => Y) i).comp measurable_snd)
  refine ⟨m,Measure.eq_infinitePi (fun _ => μ.prod ν) ?_⟩
  intro I T hT
  have hm := m (MeasurableSet.pi I.countable_toSet (fun i _ => hT i))
  rw [Measure.map_apply m (MeasurableSet.pi I.countable_toSet (fun i _ => hT i)),
    Measure.prod_apply hm]
  let f := fun (i : ℤ) (x : X) => ν (Prod.mk x ⁻¹' T i)
  have mf : ∀ i, Measurable (f i) := fun i => measurable_measure_prodMk_left (hT i)
  have ind : iIndepFun (fun i (x : Path X) => f i (x i)) (Line.independent μ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => μ) mf

  refine Eq.trans ?_ ((lintegral_prod_eq_prod_lintegral_of_indepFun I _ ind
    (fun i => (mf i).comp (measurable_pi_apply i))).trans ?_)
  · apply lintegral_congr
    intro x
    have pre : (Prod.mk x) ⁻¹' (Sharp.zipper ⁻¹' ((I : Set ℤ).pi T)) =
        (I : Set ℤ).pi (fun i => Prod.mk (x i) ⁻¹' T i) := rfl
    rw [pre,Line.independent,Measure.infinitePi_pi _ (fun i _ =>
      measurable_prodMk_left (hT i))]
  apply Finset.prod_congr rfl
  intro i _
  have site : MeasurePreserving (fun x : Path X => x i) (Line.independent μ) μ :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ i⟩
  rw [Measure.prod_apply (hT i)]
  exact site.lintegral_comp (mf i)

def unpair (x : Path (X × Y)) := (Prod.fst ∘ x,Prod.snd ∘ x)

theorem unpair_mp :
    MeasurePreserving unpair (Line.independent (μ.prod ν))
      ((Line.independent μ).prod (Line.independent ν)) := by
  have m : Measurable (unpair (X := X) (Y := Y)) :=
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst).prodMk
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).snd)
  refine ⟨m,?_⟩
  rw [←(pair_mp μ ν).map_eq,Measure.map_map m (pair_mp μ ν).measurable,
    show unpair ∘ Sharp.zipper = (id : Path X × Path Y → _) from rfl,Measure.map_id]

end CutOverlaps.History.Junction.Border
end

/-! A rational ratio with a large digit alphabet and an exponent strictly
between log N and log (2N). The numerator can be arbitrarily large while
the denominator stays one more than a multiple of it. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

def ratio (B a : ℕ) := (a:ℝ) / (B+1)
def exponent (B a : ℕ) := -Real.log (ratio B a)
def gain (m k B : ℕ) : ℝ := Real.log B / (2*m*k)

structure Scale (m k N B a : ℕ) : Prop where
  two : 2 ≤ B
  long : 2*(N+3) ≤ B+1
  alpha : 0 < a
  less : a < B+1
  coprime : Nat.Coprime (B+1) a
  low : Real.log N < exponent B a
  high : exponent B a < Real.log (2*N)
  paid : ((m*k+1:ℕ):ℝ) * exponent B a ≤ gain m k B

namespace Scale
variable {m k N B a : ℕ}

theorem positive (h : Scale m k N B a) : 0 < ratio B a :=
  div_pos (Nat.cast_pos.mpr h.alpha) (by positivity)

theorem small (h : Scale m k N B a) : ratio B a < 1 := by
  rw [ratio,div_lt_one (by positivity)]
  exact_mod_cast h.less

theorem exponent_pos (h : Scale m k N B a) : 0 < exponent B a :=
  neg_pos.mpr (Real.log_neg h.positive h.small)

theorem exp_scale (h : Scale m k N B a) (n : ℕ) :
    Real.exp (-(n * exponent B a)) = ratio B a ^ n := by
  rw [exponent,mul_neg,neg_neg,Real.exp_nat_mul,Real.exp_log h.positive]

end Scale

theorem choose (m k N : ℕ) [NeZero m] [NeZero k] (hn : 5 ≤ N) :
    ∃ B a : ℕ, ∃ _ : NeZero B, Scale m k N B a := by
  let pay := ((m*k+1:ℕ):ℝ) * Real.log (2*N) * (2*m*k)
  obtain ⟨s,hs⟩ := exists_nat_gt (Real.exp pay)
  let a := s+4
  let B := (N+1)*a
  have pa : 0 < a := by unfold a; omega
  have an : a ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have bl : 2*(N+3) ≤ B+1 := by
    have f : (N+1)*4 ≤ B := Nat.mul_le_mul_left (N+1) (by unfold a; omega)
    omega
  have hb : 2 ≤ B := by omega
  have cp : Nat.Coprime (B+1) B := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have low : Real.log N < exponent B a := by
    rw [exponent,ratio,←Real.log_inv,inv_div]
    apply Real.log_lt_log (by exact_mod_cast (show 0 < N by omega))
    rw [lt_div_iff₀ (by positivity)]
    have e : N*a < B+1 := by unfold B; rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast e
  have high : exponent B a < Real.log (2*N) := by
    rw [exponent,ratio,←Real.log_inv,inv_div]
    apply Real.log_lt_log (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have e : B+1 < 2*N*a := by
      have u : 2*a ≤ N*a := Nat.mul_le_mul_right _ (by omega)
      unfold B
      rw [Nat.add_mul,one_mul,mul_assoc]
      omega
    exact_mod_cast e
  letI : NeZero B := ⟨by omega⟩
  refine ⟨B,a,inferInstance,hb,bl,pa,by omega,
    Nat.Coprime.of_dvd_right (dvd_mul_left a (N+1)) cp,low,high,?_⟩
  have pm := NeZero.pos m
  have pk := NeZero.pos k
  have budget : pay ≤ Real.log B := by
    have h := Real.log_le_log (Real.exp_pos pay) (hs.le.trans
      (Nat.cast_le.mpr (show s ≤ B by unfold a at an; omega)))
    rwa [Real.log_exp] at h
  rw [gain,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg _)) (by positivity)).trans budget

end CutOverlaps.History.Junction.Border
end

/-! Each half alone recovers the time-zero state by transporting the
reported states and taking their eventual strict majority. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N : ℕ} [NeZero m] {P : Finset (Record.Code N)}

def leftState (x : Stream (A m k B P)) : Fin m :=
  majority (fun n => seen (x n) - debt x (n+1))

def rightState (x : Stream (A m k B P)) : Fin m :=
  majority (fun n => seen (x n) + debt x n)

theorem left_m : Measurable (leftState (m := m) (k := k) (B := B) (P := P)) :=
  majority_m.comp (measurable_pi_iff.mpr fun n =>
    ((measurable_of_countable seen).comp (measurable_pi_apply n)).sub (debt_m (n+1)))

theorem right_m : Measurable (rightState (m := m) (k := k) (B := B) (P := P)) :=
  majority_m.comp (measurable_pi_iff.mpr fun n =>
    ((measurable_of_countable seen).comp (measurable_pi_apply n)).add (debt_m n))

theorem left_eq (z : Tracks m k B N)
    (h : Often (fun n => correct P (z.1 (-(n:ℤ)-1)))) :
    leftState (past (observe P z)) = (z.2 0).1 := by
  apply h.recover
  intro n hn
  have ok : seen (past (observe P z) n) = (z.2 (-(n:ℤ)-1)).1 :=
    transported _ _ hn
  rw [ok,backward,Nat.cast_succ,neg_add,←sub_eq_add_neg]
  exact sub_sub_cancel _ _

theorem right_eq (z : Tracks m k B N)
    (h : Often (fun n => correct P (z.1 n))) :
    rightState (future (observe P z)) = (z.2 0).1 := by
  apply h.recover
  intro n hn
  have ok : seen (future (observe P z) n) = (z.2 n).1 := by
    rw [future_at]
    exact transported _ _ hn
  rw [ok,forward,add_comm,sub_add_cancel]

end CutOverlaps.History.Junction.Border
end

/-! The record and fresh noise are a joint factor of a single iid source.
The observed process is consequently stationary and ergodic. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

theorem input_ergodic (o : Data m k B N J ε τ χ Ω) :
    Ergodic (Prod.map (shift 1) (shift 1)) (input o.p) := by
  let r := o.iid
  let ν := draw m k B
  have mp := (r.realization.prod (MeasurePreserving.id (Line.independent ν))).comp
    (unpair_mp r.draw ν)
  apply mp.ergodic_of_ergodic_semiconj
    ((Line.bernoulli (r.draw.prod ν)).ergodic one_ne_zero)
    ((measurable_shift _).prodMap (measurable_shift _))
  intro x
  exact Prod.ext (r.shift_eq (Prod.fst ∘ x)) rfl

omit [NeZero k] [NeZero B] in
theorem observe_shift (P : Finset (Record.Code N)) :
    Function.Semiconj (observe (m := m) (k := k) (B := B) P)
      (Prod.map (shift 1) (shift 1)) (shift 1) := by
  intro z
  funext i
  simp [observe,shift,add_comm]

theorem ergodic (o : Data m k B N J ε τ χ Ω) :
    Ergodic (shift 1) ((input o.p).map (observe o.P)) :=
  (MeasurePreserving.mk (observe_m _) rfl).ergodic_of_ergodic_semiconj
    (input_ergodic o) (measurable_shift _) (observe_shift _)

end CutOverlaps.History.Junction.Border
end

/-! Separate the fresh digit tape from the record, state and direction
tapes. At every site, after the starting state selects a surviving axis,
the conditional chance of hitting that axis is exactly 1/k. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

abbrev SideInfo (m k B N : ℕ) [NeZero m] :=
  Path (Letter m k B N) × Path (Fin m) × Path (Fin k)

variable {m k B N : ℕ} [NeZero m]

def assemble (x : SideInfo m k B N) (z : Path (Fin B)) : Tracks m k B N :=
  (x.1,Sharp.zipper (x.2.1,Sharp.zipper (x.2.2,z)))

variable [NeZero k] [NeZero B]

abbrev sideLaw (p : Law (Letter m k B N)) :=
  p.μ.prod ((Ribbon.iid m).prod (Ribbon.iid k))

theorem assemble_mp (p : Law (Letter m k B N)) :
    MeasurePreserving (fun t => assemble t.1 t.2)
      ((sideLaw p).prod (Ribbon.iid B)) (input p) := by
  have q := ((pair_mp (Digit.flat m) ((Digit.flat k).prod (Digit.flat B))).comp
    ((MeasurePreserving.id (Ribbon.iid m)).prod (pair_mp (Digit.flat k) (Digit.flat B)))).comp
    (measurePreserving_prodAssoc (Ribbon.iid m) (Ribbon.iid k) (Ribbon.iid B))
  exact ((MeasurePreserving.id p.μ).prod q).comp (measurePreserving_prodAssoc _ _ _)

namespace Sites

variable (P : Finset (Record.Code N)) (j : Fin m → Fin k)

def hit (i : ℤ) : Set (Path (Fin m) × Path (Fin k)) :=
  {x | x.2 i = j (x.1 0)}

omit [NeZero m] [NeZero k] in
theorem hit_m (i : ℤ) : MeasurableSet (hit j i) :=
  measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_of_countable j).comp ((measurable_pi_apply 0).comp measurable_fst))

theorem hit_rate (i : ℤ) :
    ((Ribbon.iid m).prod (Ribbon.iid k)).real (hit j i) = (k:ℝ)⁻¹ := by
  have ev : MeasurePreserving (fun x : Path (Fin k) => x i) (Ribbon.iid k) (Digit.flat k) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ i⟩
  have e (x : Path (Fin m)) : Ribbon.iid k (Prod.mk x ⁻¹' hit j i) = 1 / k := by
    exact (ev.measure_preimage (measurableSet_singleton (j (x 0))).nullMeasurableSet).trans
      (Digit.single _)
  rw [measureReal_def,Measure.prod_apply (hit_m _ _)]
  simp only [e,lintegral_const,measure_univ,mul_one,one_div,ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

def selected (i : ℤ) : Set (SideInfo m k B N) :=
  {x | correct P (x.1 i) ∧ x.2.2 i = j (x.2.1 0)}

omit [NeZero k] [NeZero B] in
theorem selected_eq (i : ℤ) :
    selected (B := B) P j i = (shift i ⁻¹' good P) ×ˢ hit j i := by
  ext x
  simp [selected,good,hit,shift]

omit [NeZero k] [NeZero B] in
theorem selected_m (i : ℤ) : MeasurableSet (selected (B := B) P j i) := by
  rw [selected_eq]
  exact ((measurable_shift i) (good_m _)).prod (hit_m _ _)

omit [NeZero B] in
theorem density (p : Law (Letter m k B N)) (i : ℕ) :
    (sideLaw p).real (selected P j i) = p.μ.real (good P) / k := by
  rw [selected_eq,sideLaw,measureReal_prod_prod,hit_rate,
    (p.moves i).measureReal_preimage (good_m P).nullMeasurableSet,div_eq_mul_inv]

end Sites
end CutOverlaps.History.Junction.Border
end

/-! The common coordinate and a cyclic array of transverse coordinates.
Every cyclic permutation acts orthogonally, even for a single block. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

open Module

abbrev Index (m k : ℕ) := Option (Fin m × Fin k)
abbrev Axes (m k : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  OrthonormalBasis (Index m k) ℝ E

variable {m k : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def axes [FiniteDimensional ℝ E] (hd : finrank ℝ E = m*k+1) : Axes m k E :=
  (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq (by simp [Index,hd]))

namespace Axes
variable (F : Axes m k E)

abbrev star : E := F none
abbrev side (s : Fin m) (j : Fin k) : E := F (some (s,j))

theorem spread (V : Submodule ℝ E) (hc : F.star ∈ V)
    (ht : ∀ s j, F.side s j ∈ V) : V = ⊤ := by
  apply top_unique
  rw [←F.toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨_|⟨s,j⟩,rfl⟩
  · exact hc
  · exact ht s j

theorem transverse_rank [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (ht : ∀ s j, F.side s j ∈ V) : m*k ≤ finrank ℝ V := by
  let f : Fin m × Fin k → V := fun i => ⟨F.side i.1 i.2,ht i.1 i.2⟩
  have h : LinearIndependent ℝ f := LinearIndependent.of_comp V.subtype
    (F.orthonormal.linearIndependent.comp some (Option.some_injective _))
  simpa using h.fintype_card_le_finrank

variable [NeZero m]

def turn (s : Fin m) : E ≃ₗᵢ[ℝ] E :=
  F.equiv F (Equiv.optionCongr (Equiv.prodCongr (Equiv.addLeft s) (Equiv.refl (Fin k))))

theorem turn_star (s : Fin m) : F.turn s F.star = F.star :=
  F.equiv_apply_basis F _ _

theorem turn_side (s t : Fin m) (j : Fin k) :
    F.turn s (F.side t j) = F.side (s+t) j :=
  F.equiv_apply_basis F _ _

theorem turn_add (s t : Fin m) : F.turn (s+t) = F.turn s * F.turn t := by
  apply F.toBasis.ext_linearIsometryEquiv
  rintro (_|⟨u,j⟩)
  · change F.turn (s+t) F.star = F.turn s (F.turn t F.star)
    rw [turn_star,turn_star,turn_star]
  · change F.turn (s+t) (F.side u j) = F.turn s (F.turn t (F.side u j))
    rw [turn_side,turn_side,turn_side,add_assoc]

theorem turn_sub (s t : Fin m) : F.turn (s-t) = F.turn s * (F.turn t)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,←F.turn_add,sub_add_cancel]

theorem faithful [NeZero k] : Function.Injective F.turn := by
  intro s t h
  have e := congrArg (fun U : E ≃ₗᵢ[ℝ] E => U (F.side 0 0)) h
  simp only [turn_side,add_zero] at e
  have := F.orthonormal.linearIndependent.injective e
  simpa using this

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Generalize the rational positional decoder to an arbitrary coprime
numerator. The differences need only lie on one line modulo the kernel. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

namespace Radix

variable {B n : ℕ} (a : ℕ)

def read (u : Fin n → Fin (B+1)) : ℝ :=
  ∑ i, ((a:ℝ) / (B+1))^i.val * (u i).val

theorem step (u : Fin (n+1) → Fin (B+1)) : read a u =
    read a (u ∘ Fin.castSucc) + ((a:ℝ) / (B+1))^n * (u (Fin.last n)).val :=
  Fin.sum_univ_castSucc _

theorem scale (u : Fin (n+1) → Fin (B+1)) :
    read a u * ((B:ℝ)+1)^n = read a (u ∘ Fin.castSucc) * ((B:ℝ)+1)^n +
      a^n * ((u (Fin.last n)).val:ℝ) := by
  rw [step,add_mul,mul_right_comm (_ ^ n) ((_ : ℕ) : ℝ) _,←mul_pow,div_mul_cancel₀ _ (by positivity)]

theorem whole (u : Fin n → Fin (B+1)) :
    ∃ m : ℕ, read a u * ((B:ℝ)+1)^n = ↑((B+1)*m) := by
  induction n with
  | zero => exact ⟨0,by simp [read]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (u ∘ Fin.castSucc)
    refine ⟨(B+1)*m + a^n * (u (Fin.last n)).val,?_⟩
    rw [pow_succ,←mul_assoc,scale,hm]
    push_cast
    ring

variable {a}

theorem last (c : Nat.Coprime (B+1) a) (u v : Fin (n+1) → Fin (B+1)) (e : read a u = read a v) :
    u (Fin.last n) = v (Fin.last n) := by
  obtain ⟨j,hj⟩ := whole a (u ∘ Fin.castSucc)
  obtain ⟨k,hk⟩ := whole a (v ∘ Fin.castSucc)
  have p := congrArg (fun x => x * ((B:ℝ)+1)^n) e
  dsimp only at p
  rw [scale,scale,hj,hk] at p
  have q : (B+1)*j + a^n * (u (Fin.last n)).val =
      (B+1)*k + a^n * (v (Fin.last n)).val := by exact_mod_cast p
  have r := congrArg (fun m => m % (B+1)) q
  simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at r
  have h := Nat.ModEq.cancel_left_of_coprime (c.pow_right n).gcd_eq_one r
  exact Fin.ext (h.eq_of_lt_of_lt (u _).isLt (v _).isLt)

theorem unique (c : Nat.Coprime (B+1) a) (u v : Fin n → Fin (B+1))
    (e : (∑ i, ((a:ℝ) / (B+1))^i.val * (u i).val) =
      ∑ i, ((a:ℝ) / (B+1))^i.val * (v i).val) : u = v := by
  change read a u = read a v at e
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have h := last c u v e
    rw [step,step,h] at e
    have k := ih (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (add_right_cancel e)
    funext i
    exact Fin.lastCases h (fun j => congrFun k j) i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem modular (h : Nat.Coprime (B+1) a) {V : Submodule ℝ E} {w : E} (hw : w ∉ V)
    (u v : Fin n → Fin (B+1)) {x y : Fin n → E}
    (along : ∀ i, x i - y i - (((u i).val:ℝ) • w - ((v i).val:ℝ) • w) ∈ V)
    (e : (∑ i : Fin n, ratio B a ^ i.val • x i) -
      (∑ i : Fin n, ratio B a ^ i.val • y i) ∈ V) : u = v := by
  rw [←Finset.sum_sub_distrib] at e
  simp only [←smul_sub] at e
  have r := V.sum_mem (t := Finset.univ) (fun (i : Fin n) _ => V.smul_mem (ratio B a ^ i.val) (along i))
  simp only [smul_sub (ratio B a ^ _) (x _ - y _) _,Finset.sum_sub_distrib] at r
  have f := V.sub_mem e r
  rw [sub_sub_cancel] at f
  simp only [smul_sub,smul_smul] at f
  rw [Finset.sum_sub_distrib,←Finset.sum_smul,←Finset.sum_smul,←sub_smul] at f
  apply unique h
  exact sub_eq_zero.mp (by_contra fun bad => hw ((Submodule.smul_mem_iff _ bad).mp f))

end Radix
end CutOverlaps.History.Junction.Border
end

/-! The only noise shared across the two observations is the initial
state, carried into the last past symbol. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

abbrev half (m k B : ℕ) [NeZero m] [NeZero k] [NeZero B] := Tape.law (draw m k B)

theorem split_input (p : Law (Letter m k B N)) :
    MeasurePreserving (Prod.map (CommonStates.Process.cut 0) (CommonStates.Process.cut 0))
      (input p) (p.pair.prod ((half m k B).prod (half m k B))) :=
  (MeasurePreserving.mk (CommonStates.Process.m_cut 0) rfl).prod
    (MeasurePreserving.mk (CommonStates.Process.m_cut 0) (Record.independent_cut (draw m k B)))

def emitPast (P : Finset (Record.Code N)) (s : Fin m) (x : Stream (Letter m k B N))
    (u : Stream (Noise m k B)) : Stream (A m k B P) := fun i =>
  emit P (x i) (u i) (if i = 0 then s else (u (i-1)).1)

def emitFuture (P : Finset (Record.Code N)) (x : Stream (Letter m k B N))
    (u : Stream (Noise m k B)) : Stream (A m k B P) := fun i =>
  emit P (x i) (u i) (u (i+1)).1

omit [NeZero k] [NeZero B] in
theorem past_eq (P : Finset (Record.Code N)) (z : Tracks m k B N) :
    past (observe P z) = emitPast P (z.2 0).1 (past z.1) (past z.2) := by
  funext i
  change emit P _ _ (z.2 (-(i:ℤ)-1+1)).1 = _
  rw [emitPast,sub_add_cancel]
  congr 1
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    change _ = (z.2 (-(i:ℤ)-1)).1
    rw [Nat.cast_succ,neg_add,←sub_eq_add_neg]

omit [NeZero k] [NeZero B] in
theorem future_eq (P : Finset (Record.Code N)) (z : Tracks m k B N) :
    future (observe P z) = emitFuture P (future z.1) (future z.2) := by
  funext i
  simp only [future_at,observe,emitFuture,Nat.cast_succ]

omit [NeZero k] [NeZero B] in
theorem emitPast_m (P : Finset (Record.Code N)) :
    Measurable (fun z : Fin m × Stream (Letter m k B N) × Stream (Noise m k B) =>
      emitPast P z.1 z.2.1 z.2.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_of_countable (fun w : Fin m × Letter m k B N × Noise m k B × Noise m k B =>
    emit P w.2.1 w.2.2.1 (if i = 0 then w.1 else w.2.2.2.1))).comp
      (show Measurable (fun z : Fin m × Stream (Letter m k B N) × Stream (Noise m k B) =>
        (z.1,z.2.1 i,z.2.2 i,z.2.2 (i-1))) by fun_prop)

omit [NeZero k] [NeZero B] in
theorem emitFuture_m (P : Finset (Record.Code N)) :
    Measurable (fun z : Stream (Letter m k B N) × Stream (Noise m k B) =>
      emitFuture P z.1 z.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_of_countable (fun w : Letter m k B N × Noise m k B × Noise m k B =>
    emit P w.1 w.2.1 w.2.2.1)).comp
      (show Measurable (fun z : Stream (Letter m k B N) × Stream (Noise m k B) =>
        (z.1 i,z.2 i,z.2 (i+1))) by fun_prop)

end CutOverlaps.History.Junction.Border
end
