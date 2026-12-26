import CutOverlaps.ChainLabels
import CutOverlaps.PacketGainSplitLaw

/-! Charge the base and the intermediate recovered symbols against a single, unshifted partial information. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Splice
open Cells Phase Components PacketGain TestGeometry
variable {K : Set unitInterval} {n m J j a c : ℕ} {d θ δ τ κ ζ ξ fee : ℝ}

variable {α : Type*} [Monoid α] {S : Pressure.System α} {w : α → ℝ}
    [MetricSpace (Scale.Support S n)] (q : Source K)
    (u : q.A → Scale.Support S n) {R U V : Cells (Path q.A)}

theorem intermediate
    (actual : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n w x)
    (known : (words q.A 1).refines (PacketGain.base R U V))
    (coarse : (classes q u (Defect.resolution n 0 / 8)).refines R)
    (free : Separate q.paths (symbol u) (U.pair V))
    (earned : entropy q.paths univ R (blank _) + d ≤
      entropy q.paths univ (PacketGain.base R U V) (blank _) + τ*n)
    (seen : ∀ k, a*n ≤ k →
      entropy q.paths univ (PacketGain.base R U V) (PacketGain.location q.model k) ≤ 3*δ*n)
    (ready : a ≤ n) (nonneg : 0 ≤ θ) (test : Middle q u R U V θ j) :
    let h := Defect.resolution n j
    (1-θ)*Scale.score (Scale.law S n w) ((S.letters.card:ℝ)^n) (h/8) + d ≤
      q.curve (h/2) + (3*δ+τ)*n + 6 := by
  let h := Defect.resolution n j
  let L := PacketGain.base R U V
  let Y := q.atScale (h/2)
  have target : (symbol u).refines R := by
    refine refines.trans ?_ coarse
    intro x y eq
    exact congrArg (Scale.part ((S.letters.card : ℝ)^n) (Defect.resolution n 0 / 8))
      (show u (y 0) = u (x 0) from eq)
  have smaller := first_window n j
  have compare := (classes_refine q u (div_le_div_of_nonneg_right smaller
    (by norm_num : (0:ℝ) ≤ 8))).trans coarse
  have high : a*n ≤ PacketGain.precision (h/2) :=
    (first_read ready).trans (Nat.floor_mono (Scale.resolution_mono
      (div_le_div_of_nonneg_right smaller (by norm_num : (0:ℝ) ≤ 2))))
  have paid : entropy q.paths univ L Y ≤ 3*δ*n := seen _ high
  have middle := middle_test q u coarse test
  dsimp only at middle ⊢
  rw [refinement_cost q.paths compare, PacketGain.base,
    middle_cost q.paths Y (fst R (U.pair V)) (target_side_info q.paths target free)] at middle
  have bound : entropy q.paths univ L (blank _) - entropy q.paths univ L Y +
      cmi q.paths (symbol u) Y L ≤ q.curve (h/2) :=
    PacketGain.chain q.paths Y known (symbol_known u)
  have fee' : entropy q.paths univ (classes q u (h/8)) (blank _) =
      Scale.score (Scale.law S n w) ((S.letters.card:ℝ)^n) (h/8) :=
    component_price q.ν u actual _ _
  rw [← fee']
  have nn := entropy_nonneg q.paths MeasurableSet.univ R (blank _)
  change (1-θ)*(entropy q.paths univ (classes q u (h/8)) (blank _) -
    entropy q.paths univ R (blank _)) ≤ cmi q.paths (symbol u) Y L + 6 at middle
  linarith only [paid,earned,bound,middle,mul_nonneg nonneg nn]

end CutOverlaps.History.Splice
end

/-! Decouple the prescribed suffix length from the accuracy of the later tests.
A stricter choice of testing parameters also works for the fixed suffix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

namespace Plan
variable (u : Plan D K A B J₀ ε)
    {ρ : ℝ} (scale : ε ≤ ρ) (small : ρ ≤ 1)

def adjust : Probe.Accuracy (ρ/10) u.θ where
  β := u.acc.β
  α := u.acc.α
  κ := u.acc.κ
  η := u.acc.η
  loss x hx := { u.acc.loss x hx with
    rate := (u.acc.loss x hx).rate.trans (div_le_div_of_nonneg_right scale (by norm_num))
    bound := by linarith only [small] }
  positive := u.acc.positive
  room := u.acc.room
  margin := u.acc.margin
  entropy := u.acc.entropy
  share := u.acc.share

def resize : Plan D K A B J₀ ρ where
  pos := u.pos.trans_le scale
  small := small
  θ := u.θ
  acc := u.adjust scale small
  B₀ := u.B₀
  H := u.H
  L₀ := u.L₀
  M := u.M
  J := u.J
  jpos := u.jpos
  F := u.F
  R := u.R
  E := u.E
  C := u.C
  b₀ := u.b₀
  δ := u.δ
  err := u.err
  a := u.a
  p := u.p
  L := u.L
  T := u.T
  scheme := {
    radius := u.scheme.radius
    ext := u.scheme.ext
    chart := u.scheme.chart
    probe := u.scheme.probe
    starting := u.scheme.starting
    repeats := u.scheme.repeats
    scale := u.scheme.scale
    schedule := u.scheme.schedule
    order := u.scheme.order
    cap := u.scheme.cap
    early := u.scheme.early
    wide := u.scheme.wide.trans (mul_le_mul_of_nonneg_right
      (by linarith only [scale]) (Nat.cast_nonneg _))
    cost := u.scheme.cost.trans (mul_le_mul_of_nonneg_right
      (by linarith only [scale]) (Nat.cast_nonneg _))
    pos := u.scheme.pos }
  live := u.live
  good := u.good
  active := u.active
  long := u.long
  large := u.large
  cap := u.cap
  first := u.first
  last := u.last
  outer := u.outer
  bound := u.bound
  paid := u.paid
  rate := u.rate
  deep := u.deep
  wide := u.wide
  nn := u.nn
  slack := u.slack.trans scale
  stopped := u.stopped
  prepared := u.prepared
  lists := u.lists

end Plan
end CutOverlaps.History.Trial
end

/-! The middle and last ranges use disjoint contributions. The larger relative loss is charged once against the entire target. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Splice
open Cells Phase Components PacketGain TestGeometry
variable {K : Set unitInterval} {n m J j a c : ℕ} {d θ δ τ κ ζ ξ fee : ℝ}

theorem price {x y H L I A r : ℝ} (positive : 0 ≤ θ) (weak : θ ≤ ξ)
    (middle : (1-θ)*x + d ≤ A + (3*δ+τ)*n + 6)
    (tail : H-y ≤ (1+2*θ)*(I-A) + r)
    (low : 0 ≤ x) (order : x ≤ y) (high : y ≤ H)
    (gap : y-x ≤ δ*n) (total : H ≤ L*n)
    (cost : 0 ≤ r) :
    H + d - (4*δ+2*ξ*L)*n - (τ*n+6+r) ≤ I := by
  have nonneg := positive.trans weak
  have last : H-y ≤ I-A+2*θ*(H-y)+r := by
    rcases le_total (I-A) (H-y) with yes | no
    · linarith only [tail,mul_le_mul_of_nonneg_left yes positive]
    have p := mul_nonneg positive (sub_nonneg.mpr high)
    linarith only [no,p,cost]
  have cap : θ*x + 2*θ*(H-y) ≤ 2*ξ*L*n := by
    linarith only [mul_nonneg positive low, mul_le_mul_of_nonneg_left order positive,
      mul_le_mul_of_nonneg_left weak (low.trans (order.trans high)),
      mul_le_mul_of_nonneg_left total nonneg]
  linarith only [middle,last,cap,gap]

variable {α : Type*} [Monoid α] {S : Pressure.System α} {w : α → ℝ}
    [MetricSpace (Scale.Support S n)] (q : Source K)
    (u : q.A → Scale.Support S n) {R U V : Cells (Path q.A)}

theorem joined (law : S.Weights n w) (hn : 0 < n)
    (wide : Pressure.bits S.letters.card < δ*J)
    (positive : 0 ≤ θ) (weak : θ ≤ ξ)
    (actual : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n w x)
    (known : (words q.A 1).refines (PacketGain.base R U V))
    (coarse : (classes q u (Defect.resolution n 0 / 8)).refines R)
    (free : Separate q.paths (symbol u) (U.pair V))
    (earned : entropy q.paths univ R (blank _) + d ≤
      entropy q.paths univ (PacketGain.base R U V) (blank _) + τ*n)
    (seen : ∀ k, a*n ≤ k →
      entropy q.paths univ (PacketGain.base R U V) (PacketGain.location q.model k) ≤ 3*δ*n)
    (ready : a ≤ n) (tests : ∀ j < J, Middle q u R U V θ j)
    (last : ∀ h : ℝ, n ≤ h →
      entropy q.paths univ (symbol u) (classes q u (2*h)) ≤
        (1+2*θ)*(q.data.information-q.curve (h/2)) + fee)
    (cost : 0 ≤ fee) :
    Pressure.entropy (S.maps n) w + d - (4*δ+2*ξ*Pressure.bits S.letters.card)*n -
      (τ*n+6+fee) ≤ q.data.information := by
  let A := (S.letters.card:ℝ)^n
  let B := Scale.score (Scale.law S n w) A
  have pos : 0 < A := pow_pos (Nat.cast_pos.mpr S.nonempty.card_pos) n
  have mono : Monotone B :=
    fun _ _ le => CollisionSum.entropy_order law.nn fun _ _ => Scale.part_nested pos le
  have cap : ∀ t, 0 ≤ B t ∧ B t ≤ Pressure.entropy (S.maps n) w := by
    intro t
    refine ⟨(weight_bounds law (Scale.part A t)).1,?_⟩
    rw [← Scale.law_entropy]
    exact CollisionSum.entropy_order law.nn
      (fun _ _ eq => congrArg (Scale.part A t) eq)
  obtain ⟨j,hj,gap⟩ := Defect.short_window hn law.entropy_upper wide mono cap
  let h := Defect.resolution n j
  have mid := intermediate q u actual known coarse free earned seen ready positive (tests j hj)
  have tail := last h (Defect.resolution_ge n j)
  rw [classes,Ordinary.conditional q u _ _ actual,Scale.law_entropy] at tail
  have le : h/8 ≤ 2*h := by linarith only [show 0 ≤ h from Defect.resolution_nonneg n j]
  exact price positive weak mid tail (cap _).1 (mono le) (cap _).2 gap law.entropy_upper cost

end CutOverlaps.History.Splice
end

/-! The same trial produces the middle test, the full dyadic test and a power estimate for the true seed distribution. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

namespace Plan
variable (u : Plan D K A B J₀ ε) {ρ : ℝ} (scale : ε ≤ ρ) (small : ρ ≤ 1)
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

variable {c F N b : ℕ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

set_option maxHeartbeats 450000 in
theorem checksWeighted {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ)
    (short : ∀ i, (r.piece i).length ≤ A) (start : u.firstScale ≤ c)
    (hz : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {w : LipEnd unitInterval → ℝ} {C : ℝ}
      (law : G.family.system.Weights n w) (hn : 0 < n) (hm : 0 < m),
      u.Timely marks n C → m ≤ B*n →
      ((u.resize scale small).sample f g marks n).middleChecksWeighted r analytic inv law hn hm c J₀ ε ∧
      ((u.resize scale small).sample f g marks n).slotChecksWeighted r analytic inv law hn hm tpl κ ε ζ ∧
      Ordinary.Power (((u.resize scale small).sample f g marks n).drawWeighted r analytic inv law hn hm) n
        ((dimH K).toReal/2) (8*u.C) := by
  let acc := relax u.acc u.pos u.small
  have mid := Stage.middle_costs D acc u.long u.cap (u.gateWidth+1)
    (Stage.restart_length G u.B₀)
  have sizes := LongRow.sizes D u.acc u.scheme u.pos hz tiny u.C u.F (20*u.M)
  filter_upwards [u.stopped,u.lists,mid,sizes,
    guards (LongRow.row_length G u.width u.C) ζ hz] with n stopped lists price size guard
  intro m w C law hn hm h copies
  have fixed : ∀ i, (marks i).length ≤ n :=
    fun i => Nat.cast_le.mp ((h.fixed i).trans h.space)
  have cross : ∀ i, (Gate.link u.L u.T i).length ≤ n :=
    fun i => Nat.cast_le.mp ((h.bridge i).trans h.space)
  have early := Nat.sqrt_le_self n
  have late := Stage.portion_le small n
  let cut := Cylinder.anchor G f (Stage.portion ρ n)
  obtain ⟨body,uniform,gate⟩ :=
    Assembly.inputsWeighted u.p u.L u.T f g cut marks r analytic inv law hn hm h.stage
      u.active u.live.le u.good.le early late late fixed cross short copies
      u.first u.last u.outer u.bound u.paid u.rate u.deep u.wide lists
  let z := (u.resize scale small).sample f g marks n
  have short_words : ∀ (e : z.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
      (z.render r e v x).length ≤ LongRow.row_length G u.width u.C * n :=
    fun e v x => LongRow.length_of_high (z.render r e v x) (body.high ((e,v),x))
  have safe := guard ((u.resize scale small).sample f g marks n) r
    (G.family.system.law_admissible (D := 0) le_rfl zero_le_one n) hn hm tpl late
    (fun i => short_words i.1.1 i.1.2 i.2)
  refine ⟨?_,?_,?_⟩
  · exact Stage.actual_middleWeighted D acc u.p (sideLaw u.p n u.L₀ u.M u.J)
      (Macro.selector u.J) f g cut marks (Gate.link u.L u.T)
      (side u.p u.L u.T n u.L₀ u.M) r analytic inv law hn hm
      (price c start) stopped uniform short copies u.last (Nat.mul_le_mul_right n u.large)
      (u.side_cost marks h) h.stage.small.thin h.stage.small.rich
      early late late fixed cross
  · exact ThreeSegment.slot_check_of_testsWeighted ((u.resize scale small).sample f g marks n) r analytic inv law
      hn hm tpl (G.family.system.law_admissible (D := 0) le_rfl zero_le_one n)
      D u.acc u.scheme u.pos u.small hz size body uniform gate safe
  intro v x
  simpa only [neg_div] using uniform.power v x

end Plan

end CutOverlaps.History.Trial
end

/-! The entropy bound for each single sample of the fixed template. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Splice
open Cells Phase Components PacketGain TestGeometry Pressure Pressure.Interval
variable {K : Set unitInterval} {n m J j a c : ℕ} {d θ δ τ κ ζ ξ fee : ℝ}

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {o : Source K}

variable {w : LipEnd unitInterval → ℝ} (z : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m) (c : ℕ)
local notation "Q" => z.drawWeighted r analytic h law hn hm
local notation "U" => z.targetWeighted r analytic h law hn hm

theorem packet
    (wide : Pressure.bits G.family.system.letters.card < δ*J)
    (positive : 0 ≤ θ) (weak : θ ≤ ξ) (short : c ≤ n) (ready : a ≤ n)
    (paid : Visible.Labelled z r analytic h law hn hm c a d δ τ)
    (tests : z.middleChecksWeighted r analytic h law hn hm c J θ)
    (last : letI := targetMetric G analytic z.d n
      ∀ t : ℝ, n ≤ t →
        Cells.entropy (Q).paths univ (symbol U) (classes Q U (2*t)) ≤
          (1+2*θ)*((Q).data.information-(Q).curve (t/2)) + fee)
    (cost : 0 ≤ fee) :
    Pressure.entropy (G.family.system.maps n) w + m*o.data.information + d -
      (4*δ+2*ξ*Pressure.bits G.family.system.letters.card)*n -
      (τ*n+6+fee) ≤ (Q).data.information := by
  letI := targetMetric G analytic z.d n
  obtain ⟨free,eq,seen,lower⟩ := paid
  have knows := symbol_known (z.packetLabelWeighted r analytic h law hn hm c)
  rw [eq] at knows seen lower
  rw [add_assoc _ _ d, add_comm (_*o.data.information)]
  refine joined Q U law hn wide positive weak (z.law_targetWeighted r analytic h law hn hm)
    knows (first_classes short Q U) free ?_ seen ready tests last cost
  rw [← add_assoc]
  exact lower

end CutOverlaps.History.Splice
end

/-! Any sufficiently large real intensity works for the exact ceiling number of copies. Its threshold is uniform in the old record and its slot count. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Splice
open Cells Phase Components PacketGain TestGeometry
variable {K : Set unitInterval} {n m J j a c : ℕ} {d θ δ τ κ ζ ξ fee : ℝ}

open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}

def Enough (G : Generators σ) (κ b : ℝ) : Prop :=
  1 ≤ b ∧ κ^⌊b⌋₊ ≤ ((G.family.system.letters.card:ℝ)^2*8)⁻¹

theorem eventually_enough (G : Generators σ) (pos : 0 ≤ κ) (weak : κ < 1) :
    ∀ᶠ b : ℝ in atTop, Enough G κ b := by
  have live : (0:ℝ) < G.family.system.letters.card :=
    Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one pos weak).eventually_lt_const
    (by positivity : (0:ℝ) < ((G.family.system.letters.card:ℝ)^2*8)⁻¹)
  filter_upwards [eventually_ge_atTop 1, (tendsto_nat_floor_atTop (α := ℝ)).eventually small]
    with b one h
  exact ⟨one,h.le⟩

variable {b : ℝ}

theorem enough_slots (o : Source K) (hb : 0 ≤ b) :
    ⌊b⌋₊*n ≤ o.data.copies b n * o.slots := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le hb) (Nat.cast_nonneg n)).trans
    (o.data.enough_slots b n)

theorem copies_bounded (o : Source K) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, o.data.copies b n ≤ (⌈b⌉₊+1)*n := by
  filter_upwards [eventually_ge_atTop o.data.slots] with n hn
  have one : 1 ≤ o.data.slots := o.data.slots_pos
  have h := o.data.slots_upper hb hn
  have bound : b+1 ≤ ((⌈b⌉₊+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.le_ceil _) _
  have paid := h.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg n))
  rw [← Nat.cast_mul] at paid
  exact (Nat.le_mul_of_pos_right _ one).trans (Nat.cast_le.mp paid)

theorem packetError_nonneg (pos : 0 < θ) (n : ℕ) : 0 ≤ Ordinary.packetError θ n := by
  have nn := three_nonneg
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Ordinary.packetError Ordinary.error
  positivity

theorem absorb_error (θ : ℝ) (live : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, τ/2*n + 6 + Ordinary.packetError θ n ≤ τ*n := by
  have tiny := (Ordinary.packetError_zero θ).eventually_lt_const zero_lt_one
  filter_upwards [tiny,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (14/τ))] with n small large
  linarith only [small,(div_le_iff₀ live).mp large]

end CutOverlaps.History.Splice
end

/-! Corollary 4.9.1 on the actual repeated packet. The bound is uniform in the target probabilities and in all resolutions h ≥ n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

namespace Plan
variable (u : Plan D K A B J₀ ε) {ρ : ℝ} (scale : ε ≤ ρ) (small : ρ ≤ 1)
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

variable {c a : ℕ} {b δ ξ τ : ℝ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

set_option maxHeartbeats 1200000 in
theorem actual_tail {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ) (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (hb : Splice.Enough G κ b) (bounded : ∀ᶠ n in atTop, o.data.copies b n ≤ B*n)
    (short : ∀ i, (r.piece i).length ≤ A) (start : u.firstScale ≤ c)
    (hd : 0 < (dimH K).toReal) (half : ε < 1/2) :
    ∀ᶠ n in atTop, ∀ {w : LipEnd unitInterval → ℝ}
      (law : G.family.system.Weights n w) (hn : 0 < n) (hm : 0 < o.data.copies b n),
      let z := (u.resize scale small).sample f g marks n
      letI := targetMetric G analytic z.d n
      let q := z.drawWeighted r analytic inv law hn hm
      let X := z.targetWeighted r analytic inv law hn hm
      z.middleChecksWeighted r analytic inv law hn hm c J₀ ε ∧
      ∀ t : ℝ, n ≤ t →
        Cells.entropy q.paths univ (symbol X) (classes q X (2*t)) ≤
          (1+2*ε)*(q.data.information-q.curve (t/2)) + Ordinary.packetError ε n := by
  obtain ⟨l,q₀,ζ,margin⟩ := Scale.exists_margins u.pos
  obtain ⟨C,timely⟩ := u.timely marks
  obtain ⟨C',late⟩ := (u.resize scale small).timely marks
  have positive : 0 < b := zero_lt_one.trans_le hb.1
  have checks := u.checksWeighted scale small f g marks r analytic inv tpl guards short start
    margin.2.2.2.2.1 margin.2.2.2.2.2.1
  have tails := Ordinary.weighted_packet (half_pos hd) (by positivity : (0:ℝ) ≤ 8*u.C)
    u.pos half margin analytic inv o r
  filter_upwards [timely,late,bounded,checks,tails,padded_length o r positive (u.resize scale small).limit]
    with n h late' count test tail length
  intro w law hn hm z
  letI := targetMetric G analytic z.d n
  obtain ⟨middle,slots,power⟩ := test law hn hm h count
  have linear := ((u.resize scale small).accounting f g marks late' hn).2.1
  have rows := z.slot_rowsWeighted r analytic inv law hn hm tpl nonneg weak hb.2
    (Splice.enough_slots o positive.le) slots
  exact ⟨middle,tail z law hn hm power (length z linear) rows⟩

end Plan
end CutOverlaps.History.Trial
end

/-! Use the same fixed markers for both ends and the full finite list of intermediate scales. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

namespace Plan
variable (u : Plan D K A B J₀ ε) {ρ : ℝ} (scale : ε ≤ ρ) (small : ρ ≤ 1)
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

variable {c a : ℕ} {b δ ξ τ : ℝ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

variable {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Weights n (p n))

set_option maxHeartbeats 800000 in
theorem combine {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ) (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (hb : Splice.Enough G κ b) (bounded : ∀ᶠ n in atTop, o.data.copies b n ≤ B*n)
    (short : ∀ i, (r.piece i).length ≤ A) (start : u.firstScale ≤ c)
    (hd : 0 < (dimH K).toReal) (half : ε < 1/2)
    (wide : Pressure.bits G.family.system.letters.card < δ*J₀)
    (budget : ε ≤ ξ)
    {N : ℕ → ℕ} (mono : StrictMono N) (hn : ∀ i, 0 < N i) (hm : ∀ i, 0 < o.data.copies b (N i))
    (seen : ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
      Visible.Labelled ((u.resize scale small).sample f g marks (N i)) r analytic inv
        (valid (N i)) (hn i) (hm i) c a (u.a*(u.width*(N i:ℝ))) δ τ) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
      let n := N i
      let z := (u.resize scale small).sample f g marks n
      let q := z.drawWeighted r analytic inv (valid n) (hn i) (hm i)
      Pressure.entropy (G.family.system.maps n) (p n) +
        o.data.copies b n * o.data.information + u.a * (u.width*(n:ℝ)) -
        (4*δ+2*ξ*Pressure.bits G.family.system.letters.card)*n - τ*n ≤ q.data.information := by
  intro τ live
  have large := mono.tendsto_atTop
  have tests := u.actual_tail scale small f g marks r analytic inv tpl guards nonneg weak hb bounded
    short start hd half
  filter_upwards [seen (τ/2) (half_pos live), large.eventually tests,
    large.eventually (eventually_ge_atTop c),large.eventually (eventually_ge_atTop a),
    large.eventually (Splice.absorb_error ε live)] with i paid test hc ha cost
  intro n z q
  obtain ⟨middle,tail⟩ := test (valid n) (hn i) (hm i)
  refine (sub_le_sub_left cost _).trans ?_
  exact Splice.packet z r analytic inv (valid n) (hn i) (hm i) c wide u.pos.le budget
    hc ha paid middle tail (Splice.packetError_nonneg u.pos n)

end Plan
end CutOverlaps.History.Trial
end

/-! Choose the marker family and the subsequence once for the whole joined estimate. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

namespace Plan
variable (u : Plan D K A B J₀ ε) {ρ : ℝ} (scale : ε ≤ ρ) (small : ρ ≤ 1)
    (f g : σ)

variable {c a : ℕ} {b δ ξ τ : ℝ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

variable {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Weights n (p n))

set_option maxHeartbeats 1000000 in
theorem splice_fixed {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ) (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (hb : Splice.Enough G κ b) (bounded : ∀ᶠ n in atTop, o.data.copies b n ≤ B*n)
    (short : ∀ i, (r.piece i).length ≤ A)
    (hd : 0 < (dimH K).toReal) (half : ε < 1/2)
    (wide : Pressure.bits G.family.system.letters.card < δ*J₀)
    (budget : ε ≤ ξ) (pos : 0 < δ) (minimum : ℕ)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (diff : ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x)
    (compact : IsCompact K) (live : K.Nonempty) (thin : (dimH K).toReal < 1) :
    ∃ c ≥ minimum, ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G,
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ (hn : ∀ i, 0 < N i)
        (hm : ∀ i, 0 < o.data.copies b (N i)) (a : ℕ), ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
          let n := N i
          let z := (u.resize scale small).sample f g marks n
          let q := z.drawWeighted r analytic inv (valid n) (hn i) (hm i)
          Visible.Labelled z r analytic inv (valid n) (hn i) (hm i) c a
            (u.a*(u.width*(n:ℝ))) δ τ ∧
          Pressure.entropy (G.family.system.maps n) (p n) +
            o.data.copies b n * o.data.information + u.a * (u.width*(n:ℝ)) -
            (4*δ+2*ξ*Pressure.bits G.family.system.letters.card)*n - τ*n ≤ q.data.information := by
  have positive := zero_lt_one.trans_le hb.1
  obtain ⟨c,start,s,inst,marks,N,mono,hn,hm,a,seen⟩ :=
    (u.resize scale small).visible f g r analytic inv valid (o.data.copies b) moves np diff compact live thin
      short (copies_top o.data positive) bounded pos (max minimum u.firstScale)
  have estimates := u.combine scale small f g marks r analytic inv valid tpl guards nonneg weak hb
    bounded short ((le_max_right _ _).trans start) hd half wide budget mono hn hm seen
  refine ⟨c,(le_max_left _ _).trans start,s,inst,marks,N,mono,hn,hm,a,?_⟩
  exact fun τ paid => (seen τ paid).and (estimates τ paid)

end Plan
end CutOverlaps.History.Trial
end

/-! Proposition 4.11.1, with the suffix precision fixed before either error parameter. The loss η can be taken arbitrarily small after the marker-independent widths have been fixed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

def Joined (f : σ) (o : Source K) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Weights n (p n)) (b ε δ ξ : ℝ) : Prop :=
  ∃ (D : Distortion.Data G.map Line.segment) (A J : ℕ) (g : σ) (B₀ L₀ M : ℕ),
    0 < J ∧ 0 < L₀ ∧ 0 < M ∧
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      η * size B₀ M L₀ ≤ δ ∧
      ∃ u : Plan D K A (⌈b⌉₊+1) J ε,
        u.B₀ = B₀ ∧ u.L₀ = L₀ ∧ u.M = M ∧ u.a = (dimH K).toReal-η ∧
        ∀ minimum : ℕ,
          ∃ c ≥ minimum, ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G,
            ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ (hn : ∀ i, 0 < N i)
              (hm : ∀ i, 0 < o.data.copies b (N i)) (a : ℕ), ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
                let n := N i
                let z := u.sample f g marks n
                let q := z.drawWeighted r analytic inv (valid n) (hn i) (hm i)
                Visible.Labelled z r analytic inv (valid n) (hn i) (hm i) c a
                  (u.a*(u.width*(n:ℝ))) δ τ ∧
                Pressure.entropy (G.family.system.maps n) (p n) +
                  o.data.copies b n * o.data.information + u.a * (u.width*(n:ℝ)) -
                  (4*δ+2*ξ*Pressure.bits G.family.system.letters.card)*n - τ*n ≤ q.data.information

set_option maxHeartbeats 700000 in
theorem splice
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    (f : σ) (o : Source K) (r : Original G o)
    {p : ℕ → LipEnd unitInterval → ℝ} (valid : ∀ n, G.family.system.Weights n (p n))
    {b δ ξ : ℝ} {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ) (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (hb : Splice.Enough G κ b)
    (suffix : 0 < ε) (bound : ε ≤ 1) (pos : 0 < δ) (hx : 0 < ξ) (tiny : ξ < 1/2) :
    Joined f o r analytic inv valid b ε δ ξ := by
  obtain ⟨D⟩ := Jet.data G.mapsTo analytic (Markers.interval G analytic).slope
  obtain ⟨g,diff⟩ := Stage.different G f moves
  obtain ⟨A,short⟩ := r.short
  obtain ⟨J,early,wide⟩ := Defect.window_count (M := Pressure.bits G.family.system.letters.card) pos
  let θ := min ε (min δ ξ)
  have paid : 0 < θ := lt_min suffix (lt_min pos hx)
  have scale : θ ≤ ε := min_le_left _ _
  have loss : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have gain : θ ≤ ξ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨B₀,L₀,M,C,long,live',family⟩ := choose_family D analytic compact live pre hd thin
    moves np A (⌈b⌉₊+1) J paid (scale.trans bound)
  refine ⟨D,A,J,g,B₀,L₀,M,early,long,live',?_⟩
  filter_upwards [small_loss hd paid (size B₀ M L₀)] with η good
  obtain ⟨u,hB,hL,hM,_,rate⟩ := family η good.1 good.2.1 good.2.2
  refine ⟨good.2.2.trans loss,u.resize scale bound,hB,hL,hM,rate,?_⟩
  intro minimum
  exact u.splice_fixed scale bound f g r analytic inv valid tpl guards nonneg weak hb
    (Splice.copies_bounded o (zero_le_one.trans hb.1)) short hd (gain.trans_lt tiny)
    wide gain pos minimum moves np diff compact live thin

end CutOverlaps.History.Trial
end

/-! The comparison-list law is selected once before the old record, the target probabilities and the two error budgets. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

theorem weighted_splice
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    {atlas : Guarding.Atlas G} (q : atlas.Reserve) :
    ∀ᶠ b : ℝ in atTop, 1 ≤ b ∧
      ∀ (f : σ) (o : Source K) (r : Original G o), SlotLaw.Template q.S o r →
        ∀ {p : ℕ → LipEnd unitInterval → ℝ} (valid : ∀ n, G.family.system.Weights n (p n))
          {ε δ ξ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → 0 < ξ → ξ < 1/2 →
          Joined f o r analytic inv valid b ε δ ξ := by
  filter_upwards [Splice.eventually_enough G q.positive q.decay] with b hb
  refine ⟨hb.1,?_⟩
  intro f o r tpl p valid ε δ ξ pos small hδ hx tiny
  exact splice analytic moves np compact live pre inv hd thin f o r valid tpl
    (q.guards analytic inv) q.positive q.decay.le hb pos small hδ hx tiny

theorem original_splice
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    (crowd : ¬ ∃ C, Cylinder.Separated G C) :
    ∃ (atlas : Guarding.Atlas G) (q : atlas.Reserve),
      ∀ᶠ b : ℝ in atTop, 1 ≤ b ∧
        ∀ (f : σ) (o : Source K) (r : Original G o), SlotLaw.Template q.S o r →
          ∀ {p : ℕ → LipEnd unitInterval → ℝ} (valid : ∀ n, G.family.system.Weights n (p n))
            {ε δ ξ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → 0 < ξ → ξ < 1/2 →
            Joined f o r analytic inv valid b ε δ ξ := by
  obtain ⟨atlas⟩ := Guarding.atlas analytic moves np crowd
  obtain ⟨q⟩ := atlas.reserve
  exact ⟨atlas,q,weighted_splice analytic moves np compact live pre inv hd thin q⟩

end CutOverlaps.History.Trial
end
