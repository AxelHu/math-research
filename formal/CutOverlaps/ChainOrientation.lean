import CutOverlaps.AtlasMarkers
import CutOverlaps.PacketGainSplitRows

/-! Represent the recorded spellings in the interval packet model without altering the alphabet or its law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

def spell (G : Generators A) (w : List A) : Piece G :=
  Guarding.pack (w.map (fun i => anchor G i 1))

theorem spell_length (G : Generators A) (w : List A) :
    (spell G w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change 1 + (spell G w).length = w.length+1
    rw [ih,Nat.add_comm]

theorem spell_append (G : Generators A) (u v : List A) :
    spell G (u ++ v) = (spell G u).join (spell G v) := by
  rw [spell,List.map_append,Guarding.pack_append]
  rfl

theorem spell_power (G : Generators A) (f : A) (k : ℕ) :
    spell G (List.replicate k f) = anchor G f k := by
  apply Piece.same
  · rw [spell_length,List.length_replicate]
    rfl
  induction k with
  | zero => exact (pow_zero (G.letter f)).symm
  | succ k ih =>
    rw [List.replicate_succ]
    change (G.letter f)^1 * _ = (G.letter f)^(k+1)
    rw [pow_one,pow_succ']
    exact congrArg ((G.letter f) * ·) ih

theorem spell_flatten (G : Generators A) (w : List (List A)) :
    spell G w.flatten = Guarding.pack (w.map (spell G)) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatten_cons,spell_append,ih,List.map_cons,Guarding.pack]

structure Base (G : Generators A) (K : Set unitInterval) : Prop where
  analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval
  invariant : Invariant G K

namespace Base

variable (l : Base G K) (q : Pack A)

theorem live (a : q.R) : 0 < (spell G (q.word a)).length :=
  (spell_length G _).symm ▸ q.positive a

def source : Source K :=
  wordSource G l.analytic l.invariant q.ν (fun a => (spell G (q.word a)).length)
    (fun a => (spell G (q.word a)).value) (live (G:=G) q) 1 one_pos

def raw : Original G (l.source q) :=
  Original.realize G l.analytic l.invariant q.ν (fun a => spell G (q.word a))
    (live (G:=G) q) 1 one_pos

theorem row (w : Word q.R m) : (l.raw q).row w = spell G (q.row w) := by
  rw [Guarding.packed,Pack.row,spell_flatten,List.map_ofFn]
  rfl

end Base

end CutOverlaps.Chime
end

/-! Identify the geometric observation with the literal dyadic grid of the limit of the independent packet sequence, in its natural order. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

namespace Base
variable (l : Base G K) (q : Pack A)

abbrev point (w : Path q.R) := (l.source q).output w

abbrev grid (v : ℕ) := PacketGain.location (l.source q).model v

theorem point_limit (w : Path q.R) (x : unitInterval) :
    Tendsto (fun n => ((spell G (q.row (block 0 n w))).act x : ℝ))
      atTop (𝓝 (l.point q w)) := by
  have h := Line.prefix_limit (l.source q).model x x.property w
  rw [point,Source.output,Line.point_eq (l.source q).model]
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [←l.row q]
    exact ((congrFun (TestGeometry.read_product (l.source q).f n w) x).symm.trans
      ((l.raw q).row_action _ x))

theorem grid_at (v : ℕ) (x y : Path q.R) :
    y ∈ (l.grid q v).atPoint x ↔
      ⌊(2:ℝ)^v * l.point q y⌋ = ⌊(2:ℝ)^v * l.point q x⌋ := by
  refine (PacketGain.location_at (l.source q).model v x y).trans ?_
  have eq (z : ℝ) : Phase.digit v 0 z = ⌊(2:ℝ)^v * z⌋ := by
    rw [Phase.digit,add_zero,period,tolerance_nat,one_div,inv_pow,div_inv_eq_mul,mul_comm]
  rw [eq,eq]

end Base

end CutOverlaps.Chime
end

/-! A prescribed prefix of an independent marker has a probability that does not depend on the total marker length. The positive letter law need not be uniform. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {η : Measure A} [IsProbabilityMeasure η]

open Scan.Sampled (starts timed)

abbrev iid (η : Measure A) (m : ℕ) : Measure (Word A m) :=
  Measure.pi fun _ : Fin m => η

def chance (η : Measure A) (u : List A) : ℝ :=
  ∏ j : Fin u.length, η.real {u.get j}

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] [IsProbabilityMeasure η] in
theorem chance_pos (full : ∀ a, 0 < η.real {a}) (u : List A) :
    0 < chance η u := Finset.prod_pos fun _ _ => full _

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem prefix_chance (η : Measure A) [IsProbabilityMeasure η] (u : List A) (long : u.length ≤ s) :
    chance η u ≤ (iid η s).real {x | starts u (List.ofFn x)} := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le long
  let F : Fin (u.length+k) → Set A :=
    Fin.append (fun j : Fin u.length => {u.get j}) (fun _ : Fin k => univ)
  have subset : Set.pi univ F ⊆ {x | starts u (List.ofFn x)} := by
    intro x hx
    have left : (fun j : Fin u.length => x (Fin.castAdd k j)) = u.get := by
      funext j
      have c := hx (Fin.castAdd k j) (mem_univ _)
      simpa only [F,Fin.append_left,mem_singleton_iff] using c
    refine ⟨List.ofFn (fun j : Fin k => x (Fin.natAdd u.length j)),?_⟩
    rw [List.ofFn_add]
    rw [show (fun j : Fin u.length => x (Fin.castLE (Nat.le_add_right _ _) j)) = u.get from left,
      List.ofFn_get]
  refine le_trans ?_ (measureReal_mono subset)
  rw [iid,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,Fin.prod_univ_add]
  simp only [F,Fin.append_left,Fin.append_right,measure_univ,ENNReal.toReal_one,
    Finset.prod_const_one,mul_one]
  exact le_rfl

end CutOverlaps.Chime
end

/-! Roll all clock positions by the same offset. Only the event under test is measured on representatives of the recorded spellings. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Scan.Sampled (normalizedLaw row_law)

variable (p : Dial q f h)

abbrev sweep (t : Fin (h+1)) (w : Word p.Wheel m) : Word q.R m :=
  p.spin (fun _ => t) w

omit [Nonempty A] [Fintype A] in
theorem payment (T : Set (Word q.R m)) {c δ : ℝ} {U : List A}
    (pc : 0 ≤ c) (pd : 0 ≤ δ)
    (mass : δ ≤ p.μ.real (p.markSet U))
    (same : ∀ u v, q.row u = q.row v → (u ∈ T ↔ v ∈ T))
    (hit : ∀ w ∈ p.ready m U 0, c*(h+1) ≤
      (Finset.univ.filter fun t => sweep p t w ∈ T).card) :
    (δ/4)^m * c ≤ (Scan.law q m).real T := by
  have k := Clock.counting (p.joint m) (normalizedLaw q m) (p.ready m U 0) T
    (sweep p) (fun t => p.spin_preserving (fun _ => t)) hit
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,row_law q m T same] at k
  apply (mul_le_mul_of_nonneg_right (p.ready_mass m (J:=0) pd mass (by omega)) pc).trans
  apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+1 by positivity)
  linarith only [k]

include p in
omit [Nonempty A] [Fintype A] in
theorem clock_fits {N : ℕ} (short : ∀ a, (q.word a).length ≤ N*n) :
    h ≤ N*n := by
  let z : p.Wheel := (Classical.arbitrary _,Fin.last h)
  have cap := short (p.read z)
  rw [p.word,List.length_append,List.length_append,List.length_replicate] at cap
  have eh : z.2.val = h := rfl
  omega

end CutOverlaps.Chime
end

/-! The two assumptions on reports refer directly to the measured records and products. The inverse condition asks only for the entropy of the report itself. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock
variable {Z : ℕ → Type}

/-- One report of each requested precision, at asymptotic conditional rate δf. -/
def Supplies (G : Generators A) (Q : ℕ → Pack A) (L : ∀ n, (Q n).R → Z n)
    (δf : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ τ > 0, ∀ᶠ n in atTop,
    ∃ F : (Q n).R → ℕ,
      (∀ a b, F a = F b → ∀ z, dist ((spell G ((Q n).word a)).act z)
        ((spell G ((Q n).word b)).act z) ≤ tolerance (C*n)) ∧
      entropy (Q n).ν univ (label F) (label (L n)) ≤ (δf+τ)*n

/-- One accuracy coefficient applies to all fixed row lengths. -/
def Requires (G : Generators A) (Q : ℕ → Pack A) (L : ∀ n, (Q n).R → Z n)
    (δr : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → ∀ τ > 0, ∀ᶠ n in atTop,
    ∀ R : Word (Q n).R l → ℕ,
      (∀ a b, R a = R b → ∀ z, dist ((spell G ((Q n).row a)).act z)
        ((spell G ((Q n).row b)).act z) ≤ tolerance (C*l*n)) →
      l * Dictionary.price (Q n).ν (L n) - (δr+τ)*l*n ≤
        Dictionary.price (Scan.law (Q n) l) R

omit [Fintype A] [Nonempty A] in
theorem first {X : Type} (q : Pack A) (F : q.R → ℕ) (L : q.R → X) :
    entropy q.paths univ (symbol F) (symbol L) = entropy q.ν univ (label F) (label L) := by
  have e : (Line.independent q.ν).map (fun w => w 0) = q.ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) 0
  have h := read_entropy (measurable_pi_apply (0 : ℤ)) (Line.independent q.ν) (label F) (label L)
  rw [e] at h
  exact h

omit [Fintype A] [Nonempty A] in
theorem reverse_price {X : Type} {Q₀ : Source K} {l : ℕ} (L : Q₀.A → X)
    (R : Word Q₀.A l → ℕ) (b : ℝ)
    (h : l * Dictionary.price Q₀.ν L - b ≤ Dictionary.price (Clock.row Q₀ l) R) :
    FromRight Q₀ L R b := by
  unfold FromRight Clock.loss
  refine (right_chain R (Clock.row Q₀ l)).le.trans ?_
  rw [row_price]
  linarith only [h]

end CutOverlaps.Chime
end

/-! The record law is specified only after taking spellings. The record alphabet and all its additional labels remain unchanged. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {η : Measure A} [IsProbabilityMeasure η]

open Scan.Sampled (timed)

/-- The auxiliary space is the positive support of an arbitrary finite joint law
of the two words. Independent marker letters and the clock are sampled separately. -/
structure Draw (q : Pack A) (f : A) (η : Measure A) (s h : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  full : ∀ x, 0 < μ.real {x}
  left : X → List A
  right : X → List A
  law : ∀ T : Set (List A),
    (((iid η s).prod μ).prod (coin (h+1))).real
      (timed f (fun z => List.ofFn z.1 ++ left z.2) (fun z => right z.2) ⁻¹' T) =
      q.ν.real (q.word ⁻¹' T)

attribute [instance] Draw.space Draw.atoms Draw.finite Draw.live Draw.prob

namespace Draw
variable (p : Draw q f η s h) (full : ∀ a, 0 < η.real {a})

def dial (p : Draw q f η s h) (full : ∀ a, 0 < η.real {a}) : Dial q f h where
  X := Word A s × p.X
  μ := (iid η s).prod p.μ
  full x := by
    rw [show ({x} : Set (Word A s × p.X)) = ({x.1} : Set (Word A s)) ×ˢ {x.2} by simp,
      measureReal_prod_prod]
    apply mul_pos _ (p.full _)
    have eq : ({x.1} : Set (Word A s)) = Set.pi univ (fun j => {x.1 j}) := by
      ext y
      exact ⟨fun e _ _ => congrFun e _,fun h => funext fun j => h j (mem_univ j)⟩
    rw [eq,iid,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    exact Finset.prod_pos fun j _ => full (x.1 j)
  front z := List.ofFn z.1 ++ p.left z.2
  back z := p.right z.2
  law := p.law

theorem starts (u : List A) (len : u.length ≤ s) :
    chance η u ≤ (p.dial full).μ.real ((p.dial full).markSet u) := by
  let T := {x : Word A s | Scan.Sampled.starts u (List.ofFn x)}
  have e : ((iid η s).prod p.μ).real (T ×ˢ univ) = (iid η s).real T := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  refine (prefix_chance η u len).trans (e.ge.trans (measureReal_mono ?_))
  rintro ⟨x,y⟩ ⟨⟨w,ew⟩,_⟩
  refine ⟨w ++ p.left y,?_⟩
  change List.ofFn x ++ p.left y = _
  rw [ew,List.append_assoc]

end Draw

end CutOverlaps.Chime
end

/-! Inserting clock letters after the entire front word incurs only the original uniform distortion toll, regardless of the random cuts. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock
open History.Tail (toll cost_length)

section
variable (G) (p : Dial q f h)

def body (a : q.R) := spell G (q.word a)

def before (w : p.Wheel) :=
  (spell G (p.front w.1)).join (anchor G f w.2.val)

def after (w : p.Wheel) := spell G (p.back w.1)

theorem original (w : p.Wheel) :
    body G (p.read w) = (before G p w).join (after G p w) := by
  rw [body,p.word,spell_append,spell_append,spell_power]
  rfl

theorem rolled (w : p.Wheel) (t : Fin (h+1)) (ok : w.2.val+t.val ≤ h) :
    body G (p.read (p.roll t w)) =
      ((before G p w).join (anchor G f t.val)).join (after G p w) := by
  have e : (w.2+t).val = w.2.val + t.val := by
    rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  rw [body,p.word]
  simp only [Dial.roll,e,List.replicate_add,←List.append_assoc,spell_append,spell_power]
  rfl

end

variable (D : Distortion.Data G.map Line.segment) (p : Dial q f h)

theorem next_cost (w : p.Wheel) (i j : Fin (h+1)) (ok : w.2.val+j.val ≤ h)
    (step : j.val = i.val+1) :
    (body G (p.read (p.roll j w))).cost ≤
      (body G (p.read (p.roll i w))).cost + (-Pressure.bits G.lo + 2*toll D) := by
  let a := before G p w
  let v := anchor G f 1
  have join : a.join (anchor G f j.val) = (a.join (anchor G f i.val)).join v := by
    rw [Piece.join_assoc]
    unfold v
    congr 1
    apply Piece.same
    · exact step
    change G.letter f ^ j.val = (G.letter f ^ i.val) * G.letter f ^ 1
    rw [step,pow_add]
  rw [rolled G p w j ok,rolled G p w i (by omega),join]
  have h1 := cost_length v
  change v.cost ≤ ((1:ℕ):ℝ)*_ at h1
  rw [Nat.cast_one,one_mul] at h1
  exact (Clock.insert D _ _ v).2.trans (by linarith only [h1])

theorem gain_cost (w : p.Wheel) (t : Fin (h+1)) (ok : w.2.val+t.val ≤ h) :
    (body G (p.read w)).cost + t.val * (2 * Clock.rate G) - toll D ≤
      (body G (p.read (p.roll t w))).cost := by
  let a := before G p w
  let v := anchor G f t.val
  have c : (body G (p.read w)).cost = (a.join (after G p w)).cost :=
    congrArg Piece.cost (original G p w)
  have up : (t.val:ℝ) * (2*Clock.rate G) ≤ v.cost := by
    rw [Clock.rate,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact v.cost_controls_length
  rw [c,rolled G p _ _ ok]
  exact le_trans (sub_le_sub (add_le_add le_rfl up) le_rfl) (Clock.insert D a (after G p w) v).1

end CutOverlaps.Chime
end

/-! A fixed prefix of the independent marker places the image near each prescribed interpolation node for every clock value. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock

def initial (f g : A) (k d : ℕ) (i : Fin d) : List A :=
  List.replicate i.val f ++ List.replicate (k - i.val) g

variable {d : ℕ}

omit [Fintype A] [Nonempty A] in
theorem initial_length (i : Fin d) (large : d ≤ k) :
    (initial f g k d i).length = k := by
  rw [initial,List.length_append,List.length_replicate,List.length_replicate]
  omega

theorem near (l : Base G K) (p : Dial q f h) (hm : 1 ≤ m) {x y : ℝ}
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (i : Fin d) {w : Word p.Wheel m}
    (hw : w ∈ p.ready m (initial f g k d i) 0)
    (t : Fin (h+1)) (hy : y ∈ Line.segment) :
    |line ((l.raw q).row (sweep p t w)) y - Clock.nodes G f x d i| ≤ G.hi^(k-d) := by
  obtain ⟨a,ha⟩ := first_action (l.raw q) (sweep p t w) hm ⟨y,hy⟩
  let z := p.roll t (w ⟨0,hm⟩)
  obtain ⟨W,ex⟩ := (p.ready_at hw ⟨0,hm⟩).1
  have eq : q.word (p.read z) =
      initial f g k d i ++ (W ++ List.replicate z.2.val f ++ p.back z.1) := by
    rw [p.word,show p.front z.1 = _ from ex]
    simp only [List.append_assoc]
  let u := (spell G (W ++ List.replicate z.2.val f ++ p.back z.1)).act a
  have first : line ((l.raw q).row (sweep p t w)) y =
      line (spell G (initial f g k d i)) u := by
    rw [line_apply _ hy,ha,line_apply _ u.property]
    change ((spell G (q.word (p.read z))).act a : ℝ) = _
    rw [eq,spell_append,Piece.join_act]
  rw [first,initial,spell_append,spell_power,spell_power,line_join _ _ u.property,Clock.nodes]
  have front := (bounds (anchor G f i.val) (line_maps (anchor G g (k-i.val)) u.property) hx).2
  refine front.trans ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ G.family.hi_nonneg
    G.hi_lt.le)).trans ?_)
  have last := History.Cylinder.span (anchor G g (k-i.val)) _ u.property x hx
  rw [fixes hx gx] at last
  exact last.trans (pow_le_pow_of_le_one G.family.hi_nonneg G.hi_lt.le
    (by change k-d ≤ k-i.val; omega))

end CutOverlaps.Chime
end

/-! Retain separate linear bounds on the cost of every record and the entropy of the record law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock

variable [MeasurableSpace A] {ν : Measure A} {N : ℕ}

def Prepared (q : Pack A) (f : A) (ν : Measure A) (N n s h : ℕ) : Prop :=
  Nonempty (Draw q f ν s h) ∧
    (∀ a, n ≤ (q.word a).length ∧ (q.word a).length ≤ N*n) ∧
    Dictionary.price q.ν id ≤ N*n

theorem Prepared.size (l : Base G K) (p : Prepared q f ν N n s h) (a : q.R) :
    n ≤ ((l.raw q).piece a).length ∧ ((l.raw q).piece a).length ≤ N*n := by
  change n ≤ (spell G (q.word a)).length ∧ (spell G (q.word a)).length ≤ N*n
  rw [spell_length]
  exact p.2.1 a

theorem Prepared.costs (l : Base G K) (p : Prepared q f ν N n s h)
    (R : Distortion.Data G.map Line.segment) :
    Clock.Costs (l.source q) (Pressure.bits R.maximum)
      (2*Clock.rate G*n) ((scaleCap G N:ℝ)*n) := by
  have high : (N:ℝ)*(-Pressure.bits G.lo) ≤ scaleCap G N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have z := mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α := ℝ) n)
  have c := Clock.costs (l.raw q) R (u := n) (v := (N:ℝ)*n)
    (fun a => by exact_mod_cast p.size l a)
  constructor
  · intro a
    have y := c.bounded a
    unfold Clock.rate
    exact ⟨by linarith only [y.1],by linarith only [y.2,z]⟩
  · exact c.distortion

omit [Fintype A] [Nonempty A] in
theorem uniform_chance {d : ℕ} (full : ∀ a, 0 < ν.real {a}) (words : Fin d → List A) :
    ∃ δ > 0, ∀ i, δ ≤ chance ν (words i) := by
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t ≤ chance ν (words i) := by
    apply eventually_all.mpr
    intro i
    exact (eventually_lt_nhds (chance_pos full (words i))).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h => h.le
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and near).exists

end CutOverlaps.Chime
end

/-! Bound individual clock increments and the total change over the first half of the uniform clock range. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Chime
open Dictionary Cells History History.Cylinder History.Sets
open DistinctPressure Pressure Pressure.Interval PacketGain
open Components
open Phase (period period_pos)
open Scan.Sampled (Dial)

variable {A : Type} [Fintype A] [Nonempty A] {G : Generators A}
    {K : Set unitInterval} {q : Pack A} {f g : A} {s h m n k : ℕ}

open Clock
open History.Tail (toll)

variable (l : Base G K) (D : Distortion.Data G.map Line.segment) (p : Dial q f h)
    {U : List A} {w : Word p.Wheel m}

section
variable (hw : w ∈ p.ready m U 0)

include hw in
theorem one_tick (P : Piece G) (u t : Fin (h+1)) (end' : t.val ≤ h/2)
    (next : t.val = u.val+1) :
    depth D P (l.raw q) (sweep p t w) ≤ depth D P (l.raw q) (sweep p u w) + tick D m := by
  let L := -Pressure.bits G.lo + 2*toll D
  have step (a : Fin m) :
      ((l.raw q).piece (sweep p t w a)).cost + -L ≤ ((l.raw q).piece (sweep p u w a)).cost := by
    have b := (p.ready_at hw a).2.2
    have h' := next_cost D p (w a) u t (by omega) next
    exact add_neg_le_iff_le_add.mpr h'
  have bound : m*(-Pressure.bits G.lo+3*toll D)+toll D ≤ tick D m := Nat.le_ceil _
  have d := longer D P step
  unfold L at d
  linarith only [d,bound]

include hw in
theorem full_sweep (P : Piece G) :
    depth D P (l.raw q) (sweep p 0 w) + (m*Clock.rate G)*h -
      (m*(Clock.rate G + 2*toll D)+toll D) ≤ depth D P (l.raw q) (sweep p (half h) w) := by
  have step (a : Fin m) :
      ((l.raw q).piece (sweep p 0 w a)).cost + ((half h).val * (2*Clock.rate G)-toll D) ≤
        ((l.raw q).piece (sweep p (half h) w a)).cost := by
    have b := (p.ready_at hw a).2.2
    have e : sweep p 0 w a = p.read (w a) := by simp [sweep,Dial.spin,Dial.roll]
    rw [e,←add_sub_assoc]
    exact gain_cost D p (w a) (half h) (by change _ + h/2 ≤ _; omega)
  have lo : (h:ℝ) ≤ 2*((half h).val:ℝ) + 1 :=
    by exact_mod_cast (show h ≤ 2*(half h).val + 1 by unfold half; simp only; omega)
  have b := mul_le_mul_of_nonneg_right lo
    (mul_nonneg (Nat.cast_nonneg m) (Clock.rate_pos G).le)
  linarith only [b,longer D P step]
end

variable {b J : ℕ} (win : Clock.Window D m b J h n)

include win in
theorem reaches (hw : w ∈ p.ready m U 0) (P : Piece G) :
    depth D P (l.raw q) (sweep p 0 w) + b*n + 1 ≤ depth D P (l.raw q) (sweep p (half h) w) := by
  have hi : ((b:ℝ)+1)*n ≤ m*Clock.rate G*h := by
    rw [mul_assoc (m:ℝ)]
    have h₁ := mul_le_mul_of_nonneg_right win.speed (Nat.cast_nonneg (α := ℝ) h)
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr win.clock
    rw [Nat.cast_mul] at h₂
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (b:ℝ)+1)]
  have u := win.budget
  unfold tollBound at u
  linarith only [u,hi,full_sweep l D p hw P]

end CutOverlaps.Chime
end
