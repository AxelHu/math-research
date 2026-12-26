import CutOverlaps.JunctionConditional
import CutOverlaps.RotationShuffle

/-! A common entropy truncation for single letters and entire
blocks. Replace all words of a finite menu by one blank. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

def mask (S : Finset I) (i : I) : Option I := if i ∈ S then none else some i

def censored (X : Report Ω I) (S : Finset I) := X.post (mask S)

theorem censor_finite (c : FiniteCost μ X) (S : Finset I) :
    FiniteCost μ (censored X S) :=
  (finer c (Y := censored X S) (Eventually.of_forall fun _ => Eventually.of_forall
    fun _ h => congrArg (mask S) h)).1

theorem covered (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    Tendsto (fun S : Finset I => μ.real {x | X x ∈ S}) atTop (𝓝 1) := by
  let f := fun S : Finset I => {x | X x ∈ S}
  have mono : Monotone f := fun _ _ h _ hx => h hx
  have e : (⋃ S, f S) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨{X x},Finset.mem_singleton_self _⟩
  have t := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [e,measure_univ] at t
  exact ENNReal.toReal_one ▸ (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t

theorem outside_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I) :
    Tendsto (fun S : Finset I => μ.real {x | X x ∉ S}) atTop (𝓝 0) := by
  have h := (covered μ X).const_sub 1
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with S
  have e := measureReal_compl (μ := μ) (X.observe fun i => i ∈ S)
  rw [probReal_univ] at e
  exact e.symm

theorem censor_limit (c : FiniteCost μ X) :
    Tendsto (fun S : Finset I => H μ (censored X S)) atTop (𝓝 0) := by
  rw [←integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (info μ X)
    (Eventually.of_forall fun _ => (info_m _ _).aestronglyMeasurable) ?_ c ?_
  · filter_upwards with S
    filter_upwards [live μ X] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ info μ (censored X S) x from bits_nn μ _ _)]
    apply bits_le hx
    apply measureReal_mono
    · exact fun _ hy => congrArg (mask S) hy
    exact measure_ne_top _ _
  refine Eventually.of_forall fun x => ?_
  have h := ((covered μ X).log one_ne_zero).neg.div_const (Real.log 2)
  rw [Real.log_one,neg_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop ({X x} : Finset I)] with S hs
  have mem : X x ∈ S := hs (Finset.mem_singleton_self _)
  have eq : (censored X S).fibre (censored X S x) = {y | X y ∈ S} := by
    ext y
    by_cases hy : X y ∈ S <;> simp [fibre,censored,post,mask,mem,hy]
  rw [info,mass,eq]
  rfl

end CutOverlaps.History.Junction.Ledger
end

/-! A finite family of countable reports can be given together
at the sum of their separate prices. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

def vector (F : Fin n → Report Ω I) : Report Ω (Fin n → I) where
  read x i := F i x
  row v := by
    simp only [funext_iff,setOf_forall]
    exact MeasurableSet.iInter fun _ => (F _).row _

theorem vector_cost (F : Fin n → Report Ω I) (c : ∀ i, FiniteCost μ (F i)) :
    FiniteCost μ (vector F) ∧ H μ (vector F) ≤ ∑ i, H μ (F i) := by
  induction n with
  | zero =>
    have e : info μ (vector F) = fun _ => 0 := by
      funext x
      have u : (vector F).fibre (vector F x) = univ :=
        eq_univ_of_forall fun _ => funext fun i => Fin.elim0 i
      simp [info,mass,u,bits]
    simp [FiniteCost,H,e]
  | succ n ih =>
    let G := fun i : Fin n => F i.succ
    have h := ih G (fun _ => c _)
    have k := combined (c 0) h.1
    have eq (x y : Ω) (e : ((F 0).pair (vector G)) y = ((F 0).pair (vector G)) x) :
        vector F y = vector F x := by
      obtain ⟨a,b⟩ := Prod.mk.inj e
      funext i
      cases i using Fin.cases with
      | zero => exact a
      | succ i => exact congrFun b i
    have z := finer (Y := vector F) k.1
      (Eventually.of_forall fun x => Eventually.of_forall (eq x))
    rw [Fin.sum_univ_succ]
    exact ⟨z.1,z.2.trans (k.2.trans (add_le_add le_rfl h.2))⟩

theorem vector_bound (F : Fin n → Report Ω I) (c : ∀ i, FiniteCost μ (F i))
    (b : ∀ i, H μ (F i) ≤ u) :
    FiniteCost μ (vector F) ∧ H μ (vector F) ≤ n * u := by
  have h := vector_cost F c
  exact ⟨h.1,h.2.trans ((Finset.sum_le_sum (fun i _ => b i)).trans_eq (by simp))⟩

end CutOverlaps.History.Junction.Ledger
end

/-! A countable representative of the exact letter multiplicities
and the rotation coset, with no discreteness assumption on that
coset space. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

def relation (s : A → RatioMark K) (w v : List A) :=
  w.Perm v ∧ (Shuffle.rotation s w)⁻¹ * Shuffle.rotation s v ∈ CompactTurn.kernel s

def equiv (s : A → RatioMark K) : Setoid (List A) where
  r := relation s
  iseqv := by
    constructor
    · intro w
      exact ⟨List.Perm.refl w,by simp⟩
    · intro w v h
      exact ⟨h.1.symm,by simpa using (CompactTurn.kernel s).inv_mem h.2⟩
    intro w v y h g
    refine ⟨h.1.trans g.1,?_⟩
    simpa only [mul_assoc,mul_inv_cancel_left] using (CompactTurn.kernel s).mul_mem h.2 g.2

def key (s : A → RatioMark K) (w : List A) := (Quotient.mk (equiv s) w).out

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem key_iff {w v : List A} :
    key s w = key s v ↔ w.Perm v ∧
      (Shuffle.rotation s w)⁻¹ * Shuffle.rotation s v ∈ CompactTurn.kernel s := by
  constructor
  · intro h
    apply Quotient.exact (s := equiv s)
    rw [←Quotient.out_eq (Quotient.mk (equiv s) w),
      ←Quotient.out_eq (Quotient.mk (equiv s) v)]
    exact congrArg (Quotient.mk (equiv s)) h
  exact fun h => congrArg Quotient.out (Quotient.sound (s := equiv s) h)

def xi (s : A → RatioMark K) (n : ℕ) := (reading A n).post (key s)

theorem xi_finite (cost : FiniteCost p.μ (letter A)) (s : A → RatioMark K) (n : ℕ) :
    FiniteCost p.μ (xi s n) :=
  (finer (WordInfo.finite cost n) (Y := xi s n)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ h => congrArg (key s) h)).1

end CutOverlaps.History.Junction.Ledger
end

/-! A finite state records the rotation left over after extracting
a list of increments commuting modulo the kernel. The state space
is independent of the alphabet truncation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor CompactTurn
variable {A K T : Type*} [Fintype K] {s : A → RatioMark K}

structure Device (s : A → RatioMark K) (T : Type*) where
  start : T
  next : T → A → T
  rep : T → Turn K
  emit : T × A → Turn K
  initial : rep start = 1
  update : ∀ i a, rep i * (s a).unitaryPart = emit (i,a) * rep (next i a)
  in_rep : ∀ i, rep i ∈ CompactTurn.hull s
  in_emit : ∀ i, emit i ∈ CompactTurn.hull s
  commute : ∀ i j, (emit j * emit i)⁻¹ * (emit i * emit j) ∈ CompactTurn.kernel s

theorem device (s : A → RatioMark K) :
    ∃ F : Set (Turn K), F.Finite ∧ F.Nonempty ∧ Nonempty (Device s F) := by
  obtain ⟨d,pd,bracket⟩ := (CompactTurn.carries s).brackets
  obtain ⟨F,finite,one,sub,move⟩ := Nearby.advance (Nearby.generated s) (Nearby.letters s) pd
  have move' (i : F) (a : A) : ∃ j : F, ∃ Z ∈ Nearby.generated s,
      step Z < d ∧ i.val * (s a).unitaryPart = Z * j.val := by
    obtain ⟨W,hW,u⟩ := move i i.property a
    exact ⟨⟨W,hW⟩,u⟩
  choose next e inside small eq using move'
  refine ⟨F,finite,⟨1,one⟩,⟨⟨⟨1,one⟩,next,Subtype.val,fun i => e i.1 i.2,rfl,eq,?_,?_,?_⟩⟩⟩
  · exact fun i => (Nearby.generated s).le_topologicalClosure (sub i.property)
  · exact fun i => (Nearby.generated s).le_topologicalClosure (inside i.1 i.2)
  exact fun i j => bracket _ (inside i.1 i.2) (small _ _) _ (inside j.1 j.2) (small _ _)

namespace Device
variable (q : Device s T)

def record (i : T) : List A → List (T × A)
  | [] => []
  | a :: w => (i,a) :: record (q.next i a) w

def finish (i : T) : List A → T
  | [] => i
  | a :: w => finish (q.next i a) w

theorem forget (i : T) (w : List A) : (q.record i w).map Prod.snd = w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => simp [record,ih]

@[simp] theorem length (i : T) (w : List A) : (q.record i w).length = w.length := by
  simpa using congrArg List.length (q.forget i w)

def output (w : List (T × A)) := (w.map q.emit).prod

theorem read (i : T) (w : List A) :
    q.rep i * Shuffle.rotation s w = q.output (q.record i w) * q.rep (q.finish i w) := by
  induction w generalizing i with
  | nil => simp [record,finish,output,Shuffle.rotation]
  | cons a w ih =>
    change q.rep i * ((s a).unitaryPart * Shuffle.rotation s w) =
      (q.emit (i,a) * q.output (q.record (q.next i a) w)) * q.rep (q.finish (q.next i a) w)
    rw [←mul_assoc,q.update,mul_assoc,ih,mul_assoc]

end Device
end CutOverlaps.History.Junction.Ledger
end

/-! Permuting state-letter increments changes the product by
an element of the normal kernel. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor CompactTurn
variable {A K T : Type*} [Fintype K] {s : A → RatioMark K}

theorem right_step {U W Z : Turn K} (h : U⁻¹ * W ∈ CompactTurn.kernel s)
    (hz : Z ∈ hull s) : (U*Z)⁻¹ * (W*Z) ∈ CompactTurn.kernel s := by
  let f := (MulAut.conj Z⁻¹).toMonoidHom
  have eq (Y) : f Y = Z⁻¹ * Y * Z := by
    change Z⁻¹ * Y * (Z⁻¹)⁻¹ = _
    rw [inv_inv]
  have cont : Continuous f := by
    rw [show (f : Turn K → Turn K) = fun Y => Z⁻¹ * Y * Z from funext eq]
    fun_prop
  have keep (Y) (hy : Y ∈ hull s) : f Y ∈ hull s :=
    (eq Y).symm ▸ (hull s).mul_mem ((hull s).mul_mem ((hull s).inv_mem hz) hy) hz
  have e := CompactTurn.normal _ f cont keep _ h
  simpa only [eq,mul_inv_rev,mul_assoc] using e

namespace Device
variable (q : Device s T)

theorem output_mem (l : List (T × A)) : q.output l ∈ hull s := by
  induction l with
  | nil => exact (hull s).one_mem
  | cons h t ih => exact (hull s).mul_mem (q.in_emit h) ih

theorem output_perm {x y : List (T × A)} (h : x.Perm y) :
    (q.output x)⁻¹ * q.output y ∈ CompactTurn.kernel s := by
  induction h with
  | nil => simp
  | cons a l ih =>
    simpa only [output,List.map_cons,List.prod_cons,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      using ih
  | swap i j l =>
    simpa only [output,List.map_cons,List.prod_cons,mul_assoc] using
      right_step (q.commute i j) (q.output_mem l)
  | trans _ _ ih jh =>
    simpa only [mul_assoc,mul_inv_cancel_left] using (CompactTurn.kernel s).mul_mem ih jh

theorem recover {x y : List A} (h : (q.record q.start x).Perm (q.record q.start y))
    (e : q.finish q.start x = q.finish q.start y) : key s x = key s y := by
  apply key_iff.mpr
  refine ⟨by simpa only [q.forget] using h.map Prod.snd,?_⟩
  have read (w) : Shuffle.rotation s w =
      q.output (q.record q.start w) * q.rep (q.finish q.start w) := by
    simpa only [q.initial,one_mul] using q.read q.start w
  rw [read x,read y,e]
  exact right_step (q.output_perm h) (q.in_rep _)

end Device
end CutOverlaps.History.Junction.Ledger
end

/-! An arbitrary finite state may be recorded at the exceptional
letters only. Its price tends to zero along the same finite menus
as the single-letter censorship. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

variable {T : Type*} [Fintype T] [Nonempty T]

def tag (S : Finset I) (a : T × I) : Option (T × I) :=
  if a.2 ∈ S then none else some a

def choices (T : Type*) [Fintype T] : Option I → Finset (Option (T × I))
  | none => {none}
  | some i => Finset.univ.image fun t : T => some (t,i)

omit [Countable I] in
theorem choices_live (T : Type*) [Fintype T] [Nonempty T] (i : Option I) :
    (choices T i).Nonempty := by
  cases i
  · exact Finset.singleton_nonempty _
  exact Finset.univ_nonempty.image _

def ticket (T : Type*) [Fintype T] (μ : Measure Ω) (X : Report Ω I) (S : Finset I) :=
  H μ (censored X S) + μ.real {x | X x ∉ S} * (Real.log (Fintype.card T) / Real.log 2)

theorem ticket_zero (T : Type*) [Fintype T] (c : FiniteCost μ X) :
    Tendsto (ticket T μ X) atTop (𝓝 0) := by
  simpa only [ticket,zero_mul,add_zero] using (censor_limit c).add
    ((outside_zero μ X).mul_const (Real.log (Fintype.card T) / Real.log 2))

theorem tag_price (c : FiniteCost μ X) (S : Finset I) (Y : Report Ω (Option (T × I)))
    (ok : ∀ x, ∃ t, Y x = tag S (t,X x)) :
    FiniteCost μ Y ∧ H μ Y ≤ ticket T μ X S := by
  let B := {x | X x ∉ S}
  let L := Real.log (Fintype.card T) / Real.log 2
  let g := B.indicator fun _ => L
  have m : MeasurableSet B := X.observe fun i => i ∉ S
  have j : Integrable g μ := (integrable_const _).indicator m
  have a (x) : Y x ∈ choices T (censored X S x) := by
    obtain ⟨t,e⟩ := ok x
    by_cases h : X x ∈ S
    · simp [e,tag,censored,post,mask,h,choices]
    simp [e,tag,censored,post,mask,h,choices]
  have rate (x) : Real.log (choices T (censored X S x)).card / Real.log 2 ≤ g x := by
    by_cases h : X x ∈ S
    · simp [censored,post,mask,h,g,B,choices]
    simp only [censored,post,mask,if_neg h,g,indicator_of_mem (show x ∈ B from h)]
    apply div_le_div_of_nonneg_right _ log_two_pos.le
    apply Real.log_le_log (Nat.cast_pos.mpr (choices_live _ _).card_pos)
    exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)
  have e := from_menu (censor_finite c S) (choices_live T) (Y := Y)
    (Eventually.of_forall a) j (Eventually.of_forall rate)
  have h := finer (Y := Y) e.1 (Eventually.of_forall fun _ => Eventually.of_forall
    fun _ he => congrArg Prod.snd he)
  refine ⟨h.1,h.2.trans (e.2.trans_eq ?_)⟩
  rw [show (∫ x, g x ∂μ) = μ.real B * L from by
    unfold g
    rw [integral_indicator m,setIntegral_const,smul_eq_mul]]
  rfl

end CutOverlaps.History.Junction.Ledger
end

/-! Preserve all multiplicities with a finite histogram for the
ordinary letters and the marked exceptional positions. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A T : Type*}

theorem tag_count (S : Finset A) (w : List (T × A)) (a : T × A) (h : a.2 ∉ S) :
    (w.map (tag S)).count (some a) = w.count a := by
  have e (y : T × A) : tag S y = some a ↔ y = a := by
    by_cases hy : y.2 ∈ S
    · have ne : y ≠ a := fun eq => h (eq ▸ hy)
      simp [tag,hy,ne]
    simp [tag,hy]
  induction w with
  | nil => rfl
  | cons y w ih => simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,e]

def tally (S : Finset A) (w : Fin n → T × A) : T × S → Fin (n+1) :=
  fun a => ⟨(List.ofFn w).count (a.1,a.2.val),
    Nat.lt_succ_of_le (List.count_le_length.trans_eq List.length_ofFn)⟩

theorem perm_of_tally (S : Finset A) {x y : Fin n → T × A}
    (same : tally S x = tally S y) (outside : (tag S) ∘ x = (tag S) ∘ y) :
    (List.ofFn x).Perm (List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a.2 ∈ S
  · exact congrArg Fin.val (congrFun same (a.1,⟨a.2,h⟩))
  rw [←tag_count S _ a h,←tag_count S (List.ofFn y) a h,List.map_ofFn,List.map_ofFn,outside]

end CutOverlaps.History.Junction.Ledger
end

/-! The finite part of the record consists only of its terminal
state and ordinary state-letter counts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor CompactTurn
variable {A K T : Type*} [Fintype K] {s : A → RatioMark K}

namespace Device
variable (q : Device s T)

def marked (w : Word A n) : Fin n → T × A :=
  fun i => (q.record q.start (List.ofFn w)).get ⟨i.val,by simp⟩

theorem array (w : Word A n) :
    List.ofFn (q.marked w) = q.record q.start (List.ofFn w) := by
  let l := q.record q.start (List.ofFn w)
  have e : l.length = n := by simp [l]
  exact (List.ofFn_congr e l.get).symm.trans (List.ofFn_get l)

theorem mark_letter (w : Word A n) (i : Fin n) : (q.marked w i).2 = w i := by
  have e := q.forget q.start (List.ofFn w)
  rw [←q.array,List.map_ofFn] at e
  exact congrFun (List.ofFn_injective e) i

def recordKey (S : Finset A) (w : Word A n) : T × (T × S → Fin (n+1)) :=
  (q.finish q.start (List.ofFn w),tally S (q.marked w))

theorem determines {S : Finset A} {w v : Word A n}
    (inside : q.recordKey S w = q.recordKey S v)
    (out : tag S ∘ q.marked w = tag S ∘ q.marked v) :
    key s (List.ofFn w) = key s (List.ofFn v) := by
  apply q.recover _ (congrArg Prod.fst inside)
  rw [←q.array,←q.array]
  exact perm_of_tally S (congrArg Prod.snd inside) out

end Device
end CutOverlaps.History.Junction.Ledger
end

/-! Stationarity pays for an exceptional record at each slot,
regardless of how the state there depends on the rest of the word. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

variable {T : Type*} [Fintype T] [Nonempty T]

namespace Device
variable (q : Device s T)

def outside (D : Finset A) (i : Fin n) :=
  (Scheme.raw A n).post (fun w => tag D (q.marked w i))

def counts (D : Finset A) (n : ℕ) :=
  (Scheme.raw A n).post (q.recordKey D)

def desk (D : Finset A) (n : ℕ) :=
  (q.counts D n).pair (vector (fun i : Fin n => q.outside D i))

omit [Nonempty T] in
theorem price_move (T : Type*) [Fintype T] (p : Law A) (D : Finset A) (j : ℕ) :
    ticket T p.μ ((letter A).pull (p.moves j).measurable) D =
    ticket T p.μ (letter A) D := by
  unfold ticket
  exact congrArg₂ (· + ·) (h_pull (p.moves j) (censored (letter A) D))
    (congrArg (· * _) ((p.moves j).measureReal_preimage
      ((letter A).observe fun a => a ∉ D).nullMeasurableSet))

theorem slot_cost (c : FiniteCost p.μ (letter A)) (D : Finset A) (i : Fin n) :
    FiniteCost p.μ (q.outside D i) ∧
    H p.μ (q.outside D i) ≤ ticket T p.μ (letter A) D := by
  rw [←price_move T p D i.val]
  refine tag_price (cost_pull (p.moves i.val) c) D (q.outside D i) ?_
  intro x
  refine ⟨(q.marked (block 0 n x) i).1,congrArg (tag D) (Prod.ext rfl ?_)⟩
  change (q.marked (block 0 n x) i).2 = shift i.val x 0
  rw [q.mark_letter]
  simp [block,shift]

omit [Fintype T] [Nonempty T] in
theorem identifies (D : Finset A) (n : ℕ) (x y : Path A)
    (e : q.desk D n y = q.desk D n x) :
    xi s n y = xi s n x := by
  change key s (chunk n y) = key s (chunk n x)
  rw [←Scheme.letters,←Scheme.letters]
  exact q.determines (S := D) (congrArg Prod.fst e) (congrArg Prod.snd e)

end Device
end CutOverlaps.History.Junction.Ledger
end

/-! All multiplicities from the ordinary part of the input,
together with the final state, have polynomially many values. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

variable {T : Type*} [Fintype T] [Nonempty T]

namespace Device
variable (q : Device s T)

def bill (T : Type*) [Fintype T] (d n : ℕ) :=
  (Real.log (Fintype.card T) + ((Fintype.card T * d : ℕ) : ℝ) * Real.log ((n:ℝ)+1)) /
    Real.log 2

theorem counts_price (p : Law A) (D : Finset A) (n : ℕ) :
    FiniteCost p.μ (q.counts D n) ∧ H p.μ (q.counts D n) ≤ bill T D.card n := by
  have h := Report.uniform p.μ (q.counts D n)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,bill]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_mul]

include q in
theorem price (p : Law A) (c : FiniteCost p.μ (letter A)) (D : Finset A) (n : ℕ) :
    H p.μ (xi s n) ≤ bill T D.card n + n * ticket T p.μ (letter A) D := by
  have a := q.counts_price p D n
  have b := vector_bound (μ := p.μ) (fun i : Fin n => q.outside D i)
    (fun i => (q.slot_cost c D i).1) (fun i => (q.slot_cost c D i).2)
  have h := combined a.1 b.1
  have f := finer (Y := xi s n) h.1
    (Eventually.of_forall fun x => Eventually.of_forall (q.identifies D n x))
  exact f.2.trans (h.2.trans (add_le_add a.2 b.2))

end Device
end CutOverlaps.History.Junction.Ledger
end

/-! The same elementary limit controls finite counts in both
parts of the entropy ledger. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

theorem sublinear :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have a := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t
  have l := a.div (tendsto_natCast_div_add_atTop (1:ℝ)) one_ne_zero
  rw [zero_div] at l
  apply l.congr'
  filter_upwards with n
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ)+1 ≠ 0) _ _

theorem Device.bill_zero (T : Type*) [Fintype T] (d : ℕ) :
    Tendsto (fun n : ℕ => bill T d n / n) atTop (𝓝 0) := by
  have l := ((tendsto_const_nhds (x := Real.log (Fintype.card T))).div_atTop
    tendsto_natCast_atTop_atTop).add (sublinear.const_mul ((Fintype.card T * d : ℕ) : ℝ))
  have h := l.div_const (Real.log 2)
  rw [mul_zero,add_zero,zero_div] at h
  apply h.congr'
  filter_upwards with n
  rw [bill,div_right_comm _ (Real.log 2)]
  congr 1
  rw [add_div,mul_div_assoc]

end CutOverlaps.History.Junction.Ledger
end

/-! A single vanishing error controls every discarded event of a
given word length, including events selected after other parameters.
All costs below are in bits. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

variable (c : WordCode p S N)

def deviation (n : ℕ) := ∫ x, |(c.size n x:ℝ)/n - c.mean| ∂p.μ

def waste := c.mean * Real.log (2*N) / Real.log 2

def overhead (n : ℕ) := (c.cap n / n + Real.log (2*N) * deviation c n) / Real.log 2

omit [Countable A] [MeasurableSingletonClass A] in
theorem log_nn (u : 0 < N) : 0 ≤ Real.log ((2:ℝ)*N) := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast u
  exact Real.log_nonneg (by linarith)

omit [Countable A] [MeasurableSingletonClass A] in
theorem waste_nn (u : 0 < N) : 0 ≤ waste c :=
  div_nonneg (mul_nonneg c.mean_nn (log_nn u)) log_two_pos.le

theorem overhead_zero : Tendsto (overhead c) atTop (𝓝 0) := by
  simpa only [overhead,deviation,mul_zero,add_zero,zero_div] using
    (c.cap_limit.add (c.length_limit.const_mul (Real.log (2*N)))).div_const (Real.log 2)

theorem length_tail (n : ℕ) (B : Set (Path A)) :
    (∫ x in B, (c.size n x:ℝ) ∂p.μ) / n ≤ p.μ.real B * c.mean + deviation c n := by
  let g := fun x => (c.size n x:ℝ)/n
  have i : Integrable g p.μ := (c.length_integrable n).div_const _
  have j : Integrable (fun x => |g x - c.mean|) p.μ := (i.sub (integrable_const _)).abs
  have le (x) : g x ≤ c.mean + |g x - c.mean| := by linarith only [le_abs_self (g x - c.mean)]
  rw [←integral_div]
  apply (integral_mono i.restrict ((integrable_const c.mean).add j.restrict) le).trans
  rw [integral_add' (integrable_const _) j.restrict,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (setIntegral_le_integral j (Eventually.of_forall fun _ => abs_nonneg _))

theorem discarded (u : 0 < N) (n : ℕ) {B : Set (Path A)} (m : MeasurableSet B) :
    p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) / n ≤
      p.μ.real B * waste c + overhead c n := by
  have h := div_le_div_of_nonneg_right (c.event_cost u n m) (Nat.cast_nonneg n)
  rw [mul_div_right_comm,add_div,mul_div_assoc (Real.log (2*N))] at h
  have t := mul_le_mul_of_nonneg_left (length_tail c n B) (log_nn u)
  have j := h.trans (add_le_add le_rfl t)
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  unfold waste overhead
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [j]

theorem discard_uniform (d : IntegrableWords p S) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 ≤ C ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (n : ℕ) {B : Set (Path A)}, MeasurableSet B →
        p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) / n ≤
          p.μ.real B * C + e n := by
  obtain ⟨N,u,⟨c⟩⟩ := d.raw
  exact ⟨waste c, overhead c,waste_nn c u,overhead_zero c,fun n _ m => discarded c u n m⟩

end CutOverlaps.History.Junction.Ledger
end

/-! The initial label has zero entropy per letter. The argument
uses only a finite one-letter entropy and stationarity. Neither
a lower bound on scales nor independence of letters is used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

theorem key_rate (c : FiniteCost p.μ (letter A)) (s : A → RatioMark K) :
    Tendsto (fun n : ℕ => H p.μ (xi s n) / n) atTop (𝓝 0) := by
  obtain ⟨T,finite,nonempty,⟨q⟩⟩ := device s
  letI : Fintype T := finite.fintype
  haveI : Nonempty T := nonempty.to_subtype
  apply tendsto_order.2
  constructor
  · intro u hu
    exact Eventually.of_forall fun n => hu.trans_le (div_nonneg
      (integral_nonneg fun _ => bits_nn p.μ (xi s n) _) (Nat.cast_nonneg _))
  intro u hu
  obtain ⟨D,hD⟩ := ((ticket_zero T c).eventually (gt_mem_nhds hu)).exists
  have a : 0 + ticket T p.μ (letter A) D < u := by rwa [zero_add]
  have l := (Device.bill_zero T D.card).add_const (ticket T p.μ (letter A) D)
  filter_upwards [l.eventually (gt_mem_nhds a),eventually_gt_atTop (0:ℕ)] with n small hn
  apply lt_of_le_of_lt _ small
  have t := div_le_div_of_nonneg_right (q.price p c D n) (Nat.cast_nonneg n)
  rwa [add_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

theorem xi_rate (d : IntegrableWords p S) (s : A → RatioMark K) :
    Tendsto (fun n : ℕ => H p.μ (xi s n) / n) atTop (𝓝 0) :=
  key_rate d.paid s

end CutOverlaps.History.Junction.Ledger
end
