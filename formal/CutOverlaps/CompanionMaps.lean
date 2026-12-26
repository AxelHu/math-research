import CutOverlaps.LinePeriodic
import CutOverlaps.LineStatement

/-! The two elementary symmetries and the observable binary fragment at a cut. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Tape" => Path (Bool ⊕ Bool)

scoped instance symbol_discrete : MeasurableSingletonClass (Bool ⊕ Bool) :=
  ⟨fun _ => measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩⟩

def bit : Bool ⊕ Bool → Bool := Sum.elim id (fun _ => false)

def solitary (x : Tape) : Prop :=
  (∃ a, x (-1) = .inr a) ∧ (∃ v, x 0 = .inl v) ∧ ∃ b, x 1 = .inr b

def mixed (x : Tape) : Prop :=
  ∃ a, x 0 = .inr a ∧ x 1 = .inr (!a)

def flip (x : Tape) : Tape := fun i =>
  if solitary x then if i = 0 then .inl (!bit (x 0)) else x i else x i

def swap (x : Tape) : Tape := fun i =>
  if mixed x then if i = 0 then x 1 else if i = 1 then x 0 else x i else x i

variable {x : Tape} {i : ℤ} {n : ℕ}

theorem flip_zero (h : solitary x) : flip x 0 = .inl (!bit (x 0)) := by
  simp [flip,h]

theorem flip_off (x : Tape) (h : i ≠ 0) : flip x i = x i := by
  simp [flip,h]

theorem flip_fixed (h : ¬ solitary x) : flip x = x := by
  funext j
  simp [flip,h]

theorem swap_zero (h : mixed x) : swap x 0 = x 1 := by
  simp [swap,h]

theorem swap_one (h : mixed x) : swap x 1 = x 0 := by
  simp [swap,h]

theorem swap_off (x : Tape) (h : i ≠ 0) (h' : i ≠ 1) : swap x i = x i := by
  simp [swap,h,h']

theorem swap_fixed (h : ¬ mixed x) : swap x = x := by
  funext j
  simp [swap,h]

theorem inr_measurable (i : ℤ) : MeasurableSet {x : Tape | ∃ a, x i = .inr a} := by
  rw [setOf_exists]
  exact .iUnion fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

theorem inl_measurable (i : ℤ) : MeasurableSet {x : Tape | ∃ v, x i = .inl v} := by
  rw [setOf_exists]
  exact .iUnion fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

theorem solitary_measurable : MeasurableSet {x | solitary x} :=
  (inr_measurable (-1)).inter ((inl_measurable 0).inter (inr_measurable 1))

theorem mixed_measurable : MeasurableSet {x | mixed x} := by
  unfold mixed
  rw [setOf_exists]
  exact .iUnion fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

theorem flip_measurable : Measurable flip := by
  refine measurable_pi_lambda _ fun j => Measurable.ite solitary_measurable ?_ (measurable_pi_apply j)
  by_cases h : j = 0
  · simp only [h,if_true]
    exact (measurable_of_countable (fun z : Bool ⊕ Bool => (Sum.inl (!bit z) : Bool ⊕ Bool))).comp
      (measurable_pi_apply 0)
  simp only [h,if_false]
  exact measurable_pi_apply j

theorem swap_measurable : Measurable swap := by
  refine measurable_pi_lambda _ fun j => Measurable.ite mixed_measurable ?_ (measurable_pi_apply j)
  split_ifs <;> exact measurable_pi_apply _

def stop (n : ℕ) (x : Tape) : Prop :=
  (∀ i : ℕ, i < n → ∃ v, x i = .inl v) ∧ ∃ a, x n = .inr a

def fragAt (n : ℕ) (x : Tape) : List Bool :=
  List.ofFn fun i : Fin n => bit (x i.val)

private def hit (n : ℕ) (x : Tape) : Prop :=
  (∃ a, x n = .inr a) ∨ ¬ ∃ j : ℕ, ∃ a, x j = .inr a

private theorem hits (x : Tape) : ∃ n, hit n x := by
  by_cases h : ∃ j : ℕ, ∃ a, x j = .inr a
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,Or.inl hj⟩
  exact ⟨0,Or.inr h⟩

/-- The future up to the first marker. Return the empty list on all-bit paths. -/
def frag (x : Tape) := fragAt (Nat.find (hits x)) x

theorem frag_eq (h : stop n x) : frag x = fragAt n x := by
  have e : Nat.find (hits x) = n := by
    refine (Nat.find_eq_iff (hits x)).mpr ⟨Or.inl h.2,?_⟩
    intro k hk g
    rcases g with ⟨a,ha⟩ | g
    · obtain ⟨v,hv⟩ := h.1 k hk
      rw [hv] at ha
      contradiction
    exact g ⟨n,h.2⟩
  rw [frag,e]

theorem frag_empty (h : ¬ ∃ j : ℕ, ∃ a, x j = .inr a) : frag x = [] := by
  have e : Nat.find (hits x) = 0 := by
    exact (Nat.find_eq_iff (hits x)).mpr ⟨Or.inr h,fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  simp [frag,e,fragAt]

theorem fragAt_measurable [MeasurableSpace (List Bool)] (n : ℕ) : Measurable (fragAt n) := by
  apply (measurable_of_countable (fun w : Fin n → Bool => List.ofFn w)).comp
    (measurable_pi_lambda (fun x : Tape => fun i : Fin n => bit (x i.val))
      fun i => (measurable_of_countable bit).comp (measurable_pi_apply _))

theorem frag_measurable [MeasurableSpace (List Bool)] : Measurable frag := by
  refine Measurable.find (f := fragAt) (p := hit) fragAt_measurable ?_ hits
  intro k
  apply (inr_measurable k).union
  suffices MeasurableSet {x : Tape | ∃ j : ℕ, ∃ a, x j = .inr a} from this.compl
  rw [setOf_exists]
  exact .iUnion fun j => inr_measurable j

end CutOverlaps.Renewal
end

/-! The four analytic interval maps, their common derivative bound and their coding point. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

def H (x : ℝ) : ℝ := 3/4 + x/8 + x^2/32

def maps : Sym → ℝ → ℝ
  | .inl false => fun x => x/8
  | .inl true => fun x => (1+x)/4
  | .inr false => H
  | .inr true => H ∘ H

def basic : Base → ℝ → ℝ
  | .inl b => maps (.inl b)
  | .inr _ => H

theorem H_bounds {x : ℝ} (h : x ∈ Line.segment) : 3/4 ≤ H x ∧ H x ≤ 29/32 := by
  obtain ⟨l,r⟩ := h
  unfold H
  constructor <;> nlinarith

theorem H_forward : MapsTo H Line.segment Line.segment := by
  intro x hx
  obtain ⟨l,r⟩ := H_bounds hx
  constructor <;> linarith

theorem H_deriv (x : ℝ) : HasDerivAt H (1/8 + x/16) x := by
  have h := (((hasDerivAt_id' x).div_const 8).const_add (3/4)).add
    (((hasDerivAt_id' x).pow 2).div_const 32)
  convert h using 1
  ring

theorem H_slope {x : ℝ} (hx : x ∈ Line.segment) : 0 < deriv H x ∧ deriv H x ≤ 1/4 := by
  rw [(H_deriv x).deriv]
  constructor <;> linarith only [hx.1,hx.2]

theorem zero_deriv (x : ℝ) : HasDerivAt (maps (.inl false)) (1/8) x :=
  (hasDerivAt_id' x).div_const 8

theorem one_deriv (x : ℝ) : HasDerivAt (maps (.inl true)) (1/4) x :=
  ((hasDerivAt_id' x).const_add 1).div_const 4

theorem maps_forward (a : Sym) : MapsTo (maps a) Line.segment Line.segment := by
  rcases a with ⟨_ | _⟩ | ⟨_ | _⟩
  · intro x hx
    change x/8 ∈ Line.segment
    constructor <;> linarith only [hx.1,hx.2]
  · intro x hx
    change (1+x)/4 ∈ Line.segment
    constructor <;> linarith only [hx.1,hx.2]
  · exact H_forward
  · exact H_forward.comp H_forward

theorem maps_analytic (a : Sym) : AnalyticOnNhd ℝ (maps a) Line.segment := by
  intro x _
  have hol (y : ℝ) : AnalyticAt ℝ H y := by
    unfold H
    fun_prop
  rcases a with ⟨_ | _⟩ | ⟨_ | _⟩
  · change AnalyticAt ℝ (fun z : ℝ => z/8) x
    fun_prop
  · change AnalyticAt ℝ (fun z : ℝ => (1+z)/4) x
    fun_prop
  · exact hol x
  · exact (hol (H x)).comp (hol x)

theorem maps_slope (a : Sym) {x : ℝ} (hx : x ∈ Line.segment) :
    0 < deriv (maps a) x ∧ deriv (maps a) x ≤ 1/4 := by
  rcases a with ⟨_ | _⟩ | ⟨_ | _⟩
  · rw [(zero_deriv x).deriv]
    norm_num
  · rw [(one_deriv x).deriv]
    norm_num
  · exact H_slope hx
  · change 0 < deriv (H ∘ H) x ∧ deriv (H ∘ H) x ≤ 1/4
    rw [deriv_comp x (H_deriv _).differentiableAt (H_deriv _).differentiableAt]
    have u := H_slope hx
    have v := H_slope (H_forward hx)
    exact ⟨mul_pos v.1 u.1,
      (mul_le_of_le_one_right v.1.le (by linarith only [u.2])).trans v.2⟩

theorem maps_interval : Interval maps := by
  refine ⟨maps_forward,maps_analytic,?_⟩
  intro a x hx
  obtain ⟨l,r⟩ := maps_slope a hx
  rw [abs_of_pos l]
  exact ⟨l,by linarith⟩

theorem maps_moves : ¬ ∃ x ∈ Line.segment, ∀ a, maps a x = x := by
  rintro ⟨x,_,h⟩
  have a : x/8 = x := h (.inl false)
  have b : (1+x)/4 = x := h (.inl true)
  linarith

theorem point_data : Measurable (point maps) ∧
    ∀ x : Tape, point maps x ∈ Line.segment ∧
      point maps x = maps (x 0) (point maps (shift 1 x)) := by
  obtain ⟨r,_,_⟩ := Realized.unit_intrinsic maps_forward maps_analytic maps_interval.slope
  rw [point_eq r]
  refine ⟨measurable_subtype_coe.comp r.observation.on_core,fun x => ⟨r.coded x,?_⟩⟩
  exact congrArg (Subtype.val : r.core → ℝ) (r.observation.step x).symm

theorem maps_measurable : Measurable (point maps) := point_data.1

theorem point_mem (x : Tape) : point maps x ∈ Line.segment := (point_data.2 x).1

theorem point_step (x : Tape) :
    point maps x = maps (x 0) (point maps (shift 1 x)) := (point_data.2 x).2

end CutOverlaps.Renewal
end

/-! The normalized periodic multipliers of the words 0^n a are all distinct. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Filter

theorem zero_iterate (n : ℕ) (x : ℝ) :
    (maps (.inl false))^[n] x = (1/8:ℝ)^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,maps]
    ring

theorem periodic_deriv (n : ℕ) (x : ℝ) :
    deriv ((maps (.inl false))^[n] ∘ H) x = (1/8:ℝ)^n * (1/8 + x/16) := by
  have e : (maps (.inl false))^[n] ∘ H = fun y : ℝ => (1/8:ℝ)^n * H y :=
    funext fun y => zero_iterate n (H y)
  rw [e]
  exact ((H_deriv x).const_mul _).deriv

theorem periodic_normalized (n : ℕ) {x : ℝ} (hx : x ∈ Line.segment) {d : ℝ}
    (scale : |deriv ((maps (.inl false))^[n] ∘ H) x| =
      |deriv (maps (.inl false)) 0|^n * d) :
    1/8 + x/16 = d := by
  have p : 0 < 1/8 + x/16 := by linarith only [hx.1]
  have q : (0:ℝ) < 1/8 := by norm_num
  rw [periodic_deriv,(zero_deriv 0).deriv,abs_of_pos (mul_pos (pow_pos q n) p),
    abs_of_pos q] at scale
  exact mul_left_cancel₀ (pow_pos q n).ne' scale

theorem no_repetition : ¬ Repeated (maps (.inl false)) H 0 := by
  rintro ⟨d,h⟩
  obtain ⟨n,x,hx,fx,a⟩ := h.exists
  obtain ⟨m,⟨y,hy,fy,b⟩,lt⟩ := (h.and_eventually (eventually_gt_atTop n)).exists
  have e : y = x := by linarith only [periodic_normalized n hx a,periodic_normalized m hy b]
  subst y
  rw [Function.comp_apply,zero_iterate] at fx fy
  have less : (1/8:ℝ)^m < (1/8:ℝ)^n := by
    simpa only [one_div_pow] using
      one_div_pow_lt_one_div_pow_of_lt (show (1:ℝ) < 8 by norm_num) lt
  have pos : 0 < H x := by linarith only [(H_bounds hx).1]
  exact (mul_lt_mul_of_pos_right less pos).ne (fy.trans fx.symm)

theorem no_chart : ¬ Nonempty (Chart maps) := by
  intro h
  have fix : maps (.inl false) 0 = 0 := by norm_num [maps]
  have move : maps (.inr false) 0 ≠ 0 := by norm_num [maps,H]
  exact no_repetition (((periodic_iff maps_interval origin fix move).mpr h (.inr false)).1 move)

end CutOverlaps.Renewal
end
