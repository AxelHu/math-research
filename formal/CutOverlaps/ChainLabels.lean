import CutOverlaps.ChainSuffixes
import CutOverlaps.GateGrowthReal

/-! The base label is chosen before any markers. The number of old words may follow an arbitrary linearly bounded schedule. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Visible
open Cells Phase TestGeometry
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {o : Source K} {n m k c a A B : ℕ} {δ ε θ τ : ℝ}

theorem upper (o : Source K)
    {w : LipEnd unitInterval → ℝ} (valid : G.family.system.Weights n w)
    {I J : Type} (u : Scale.Support G.family.system n → I)
    (v : Word o.A m → J) (length : m ≤ B*n) :
    0 ≤ combined o G.family.system w u v ∧ combined o G.family.system w u v ≤
      (Pressure.bits G.family.system.letters.card + B * logLetters o) * n := by
  obtain ⟨lo,hi⟩ := weight_bounds valid u
  obtain ⟨zero,cap⟩ := old_bounds o v
  have size : (m:ℝ) ≤ B*(n:ℝ) := by exact_mod_cast length
  refine ⟨add_nonneg lo zero,?_⟩
  unfold combined
  linarith only [hi,cap,mul_le_mul_of_nonneg_left size (logLetters_nonneg o)]

variable (G) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) (o : Source K)
    {p : ℕ → LipEnd unitInterval → ℝ}

theorem stable (d : ℕ → Piece G) (length : ℕ → ℕ)
    (many : ∀ᶠ n in atTop, 0 < length n ∧ length n ≤ B*n)
    (valid : ∀ n, G.family.system.Weights n (p n))
    (start : ℕ) (pos : 0 < δ) :
    ∃ c ≥ start, ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ i, 0 < N i) ∧ (∀ i, 0 < length (N i)) ∧
      ∀ C : ℕ, ∀ᶠ i in atTop,
        let n := N i
        let m := length n
        ∀ (q : Source K) (u : q.A → Scale.Support G.family.system n)
            (π : q.A → Word o.A m) {B : Type} (g : q.A → B),
          Frame G o q (d n).value u π g →
          (∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law G.family.system n (p n) x) →
          MeasurePreserving π q.ν (Clock.row o m) →
          Clock.LowCost q (threeLabel G analytic o q (d n).value u π g c) (C*n) (δ*n) := by
  obtain ⟨z,hz⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and many)
  let size := fun i => z+i
  have grows : StrictMono size := fun _ _ h => Nat.add_lt_add_left h _
  have each (i : ℕ) := hz (size i) (Nat.le_add_right _ _)
  let r := fun n => front G analytic (d n).value n
  let v := fun n => oldTag o (d n).value.val (m := length n) n
  let fee := fun c i => combined o G.family.system (p (size i))
    (r (size i) c) (v (size i) c)
  have bound (c : ℕ) : ∀ᶠ i in atTop, 0 ≤ fee c i ∧
      fee c i ≤ (Pressure.bits G.family.system.letters.card + B * logLetters o)*size i :=
    Eventually.of_forall fun i => upper o (valid _) _ _ (each i).2.2
  obtain ⟨c,hc,j,mono,bill⟩ := stable_accuracy fee size grows.tendsto_atTop start
    ((bound start).mono (fun _ h => h.1))
    (fun a => (bound a).mono (fun _ h => h.2)) pos
  refine ⟨c,hc,size ∘ j,grows.comp mono,fun i => (each (j i)).1,
    fun i => (each (j i)).2.1,?_⟩
  intro C
  let a := max c (C+1)
  filter_upwards [bill a (hc.trans (le_max_left _ _))] with i fine
  intro n m q u π B g frame law mp
  have room : C*n+1 ≤ a*n := by
    have h := Nat.mul_le_mul_right n (le_max_right c (C+1))
    rw [Nat.succ_mul] at h
    exact (Nat.add_le_add_left (show 1 ≤ n from (each (j i)).1) _).trans h
  exact frame.lowCost analytic law mp (le_max_left _ _) room fine

end CutOverlaps.History.Visible
end

/-! The packet label splits into the component of the target, the complete auxiliary record and the old-word report. Its last two entries are jointly independent of the entire target. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Visible
open Cells Phase TestGeometry
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {o : Source K} {n m k c a A B : ℕ} {δ ε θ τ : ℝ}

variable {w : LipEnd unitInterval → ℝ} (z : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => z.drawWeighted r analytic h law hn hm
local notation "U" => z.targetWeighted r analytic h law hn hm
local notation "E" => z.extrasWeighted r analytic h law hn hm
local notation "V" => z.copiesWeighted r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "R" => (symbol (front G analytic z.d n c ∘ U))
local notation "W" => (oldTag o z.d.val (m := m) n c)
local notation "L" => (symbol (z.packetLabelWeighted r analytic h law hn hm c))

theorem split :
    Separate (Q).paths (symbol U) ((symbol E).pair (symbol (W ∘ V))) ∧
    L = PacketGain.base R (symbol E) (symbol (W ∘ V)) ∧
    entropy (Q).paths univ L (blank _) = entropy (Q).paths univ R (blank _) +
      Dictionary.price z.ν id + entropy (Q).paths univ (symbol (W ∘ V)) (blank _) := by
  have other : (symbol T).refines ((symbol E).pair (symbol (W ∘ V))) := by
    intro x y eq
    have pair : (E (y 0),V (y 0)) = (E (x 0),V (x 0)) := eq
    exact ⟨(Prod.mk.inj pair).1,congrArg W (Prod.mk.inj pair).2⟩
  have free := (Q).template_free T U (z.factorsWeighted r analytic h law hn hm) other
  have first : (symbol U).refines R := by
    intro x y eq
    exact congrArg (front G analytic z.d n c) (show U (y 0) = U (x 0) from eq)
  have label : L = PacketGain.base R (symbol E) (symbol (W ∘ V)) := symbol_triple _ _ _
  have later := z.free_oldWeighted r analytic h law hn hm W
  refine ⟨free,label,?_⟩
  rw [label,PacketGain.base,paid_label _ first free,paid_label _
    (show (symbol E).refines (symbol E) from fun _ => Subset.rfl) later,z.extra_priceWeighted,add_assoc]

end CutOverlaps.History.Visible
end

/-! Recovering the old-word term along an arbitrary schedule. The accuracy exponent of the old-word label is fixed independently of how small the normalized error must be. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Visible
open Cells Phase TestGeometry
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {o : Source K} {n m k c a A B : ℕ} {δ ε θ τ : ℝ}

open Angles
variable (o : Source K) (length : ℕ → ℕ)

theorem recovered (grow : Tendsto length atTop atTop)
    (bounded : ∀ᶠ n in atTop, length n ≤ B*n)
    (fast : o.data.lyapunov < a)
    (room : a*B ≤ c) (tol : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : Source K) (π : q.A → Word o.A (length n)),
      MeasurePreserving π q.ν (Clock.row o (length n)) →
      ∀ d : LipEnd unitInterval,
        length n * o.data.information ≤
          entropy q.paths univ (symbol (oldTag o d n c ∘ π)) (blank _) + τ*n := by
  let rate := τ/(B+1)
  have pos : 0 < rate := by unfold rate; positivity
  have transfer := transferred.{0,0,0} o.ν o.model o.sys fast pos
  filter_upwards [grow.eventually transfer,bounded] with n recover small
  intro q π mp d
  have deep : a*length n ≤ c*n :=
    (Nat.mul_le_mul_left _ small).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n room)
  obtain ⟨z,hz,know⟩ := old_reports o d deep
  refine (recover z hz _ know q.ν π mp).trans (add_le_add le_rfl ?_)
  have cap : (length n:ℝ) ≤ ((B:ℝ)+1)*n := by
    exact_mod_cast (small.trans (Nat.mul_le_mul_right n (Nat.le_succ B)))
  exact (mul_le_mul_of_nonneg_left cap pos.le).trans_eq
    (by rw [← mul_assoc,show rate*((B:ℝ)+1)=τ by unfold rate; field_simp])

end CutOverlaps.History.Visible
end

/-! A single label, its exact split and the two inequalities of Proposition 4.10.1. The posterior is controlled for all depths above one linear threshold, not only along superlinear sequences. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Visible
open Cells Phase TestGeometry
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {o : Source K} {n m k a A B : ℕ} {δ ε θ τ : ℝ}

variable {w : LipEnd unitInterval → ℝ} (z : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m) (c : ℕ)
local notation "Q" => z.drawWeighted r analytic h law hn hm
local notation "U" => z.targetWeighted r analytic h law hn hm
local notation "E" => z.extrasWeighted r analytic h law hn hm
local notation "V" => z.copiesWeighted r analytic h law hn hm
local notation "R" => (symbol (front G analytic z.d n c ∘ U))
local notation "W" => (oldTag o z.d.val (m := m) n c)
local notation "L" => (symbol (z.packetLabelWeighted r analytic h law hn hm c))

def Labelled (a : ℕ) (income δ τ : ℝ) : Prop :=
  Separate (Q).paths (symbol U) ((symbol E).pair (symbol (W ∘ V))) ∧
  L = PacketGain.base R (symbol E) (symbol (W ∘ V)) ∧
  (∀ v : ℕ, a*n ≤ v →
    entropy (Q).paths univ L (PacketGain.location (Q).model v) ≤ 3*δ*n) ∧
  entropy (Q).paths univ R (blank _) + income + m*o.data.information ≤
    entropy (Q).paths univ L (blank _) + τ*n

theorem labelled {income : ℝ}
    (fresh : income ≤ Dictionary.price z.ν id)
    (old : m*o.data.information ≤
      entropy (Q).paths univ (symbol (W ∘ V)) (blank _) + τ*n)
    (seen : ∀ v : ℕ, a*n ≤ v →
      Clock.FromLeft Q (z.packetLabelWeighted r analytic h law hn hm c) v ≤ 3*δ*n) :
    Labelled z r analytic h law hn hm c a income δ τ := by
  obtain ⟨free,label,fee⟩ := split (c := c) z r analytic h law hn hm
  refine ⟨free,label,seen,?_⟩
  rw [fee,add_assoc (_+_) _ (τ*(n:ℝ))]
  exact add_le_add (add_le_add le_rfl fresh) old

theorem superlinear {income : ℝ}
    (paid : Labelled z r analytic h law hn hm c a income δ τ)
    {v : ℝ} (high : (a:ℝ)*n ≤ v) :
    entropy (Q).paths univ L (PacketGain.location (Q).model ⌊v⌋₊) ≤ 3*δ*n :=
  paid.2.2.1 _ (Nat.le_floor (by rw [Nat.cast_mul]; exact high))

end CutOverlaps.History.Visible
end

/-! The transfer tolerance is free to decrease after the separated factors and the proportion of the suffix have been fixed. -/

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
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

local notation "ρ" => Tail.Draw.ν (main u.p n u.B₀)
local notation "γ" => sideLaw u.p n u.L₀ u.M u.J
local notation "H₁" => front u.p n u.B₀
local notation "U" => side u.p u.L u.T n u.L₀ u.M
local notation "ξ" => Macro.selector u.J
local notation "P" => Gate.link u.L u.T
local notation "ι" => Gate.idx (component u.p n u.L₀) u.M u.J
local notation "ℓ" => Gate.seen (component u.p n u.L₀) u.M u.J
local notation "d" => Cylinder.anchor G f (Stage.portion ε n)
local notation "S" => u.sample f g marks n

variable {δ : ℝ}

variable {c F N b : ℕ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

variable {w : LipEnd unitInterval → ℝ} {C : ℝ} (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted S r analytic inv law hn hm
local notation "LABEL" => ThreeSegment.packetLabelWeighted S r analytic inv law hn hm c
local notation "DIAL" => Clock.Dial (Nat.sqrt n) (Stage.portion ε n)

set_option maxHeartbeats 900000 in
theorem clock_at (tol : δ ≤ ε) (bound : u.Capacity o b N) (short : ∀ i, (r.piece i).length ≤ A)
    (test : Cylinder.ThreeTestsWeighted r analytic d marks n c b B N F (recordCost G δ b) δ)
    (fixed : Cylinder.count (Cylinder.Tickets s) ≤ n)
    (small : Cylinder.count ((DIAL × (Bool × Fin u.J)) × Gate.Index u.M u.J) ≤ δ/4*n)
    (h : u.Timely marks n C) (copies : m ≤ B*n) (linear : (S).Linear n u.limit) :
    Clock.Prepared G Q f g N n (Nat.sqrt n) (Stage.portion ε n) ∧
    ∀ {l : ℕ} (R : Word (Q).A l → ℕ), Clock.report Q R (F*l*n) →
      Clock.FromRight Q LABEL R (δ*l*n) := by
  have apart := u.p.restart_disjoint n u.B₀
  have cut : ((d).length:ℝ) ≤ 1*n := by
    rw [one_mul]
    exact Nat.cast_le.mpr (Stage.portion_le u.small n)
  have paid := bound.budget
  unfold recordCost at paid
  constructor
  · exact Stage.triple_preparedWeighted ρ γ ξ f g d marks P H₁ U r analytic inv law hn hm
      ι fixed small apart h.stage.small.apart cut (u.scale_linear marks h)
      linear short copies bound.mid bound.total (by linarith only [paid,tol])
  · intro l R report
    exact Stage.recoveredWeighted ρ γ ξ f g d marks P H₁ U r analytic inv law hn hm
      ι test small apart h.stage.small.apart cut (u.scale_linear marks h)
      linear short copies bound.head bound.mid bound.old bound.total R report

end Plan
end CutOverlaps.History.Trial
end

/-! Choosing fixed markers after the component accuracy and at any transfer tolerance. The entropy assigned to the auxiliary record has the prescribed width, without a varying loss parameter. -/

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
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

local notation "ρ" => Tail.Draw.ν (main u.p n u.B₀)
local notation "γ" => sideLaw u.p n u.L₀ u.M u.J
local notation "H₁" => front u.p n u.B₀
local notation "U" => side u.p u.L u.T n u.L₀ u.M
local notation "ξ" => Macro.selector u.J
local notation "P" => Gate.link u.L u.T
local notation "ι" => Gate.idx (component u.p n u.L₀) u.M u.J
local notation "d" => Cylinder.anchor G f (Stage.portion ε n)
local notation "S" => u.sample f g marks n

variable {δ : ℝ}

open Cylinder

theorem visible_select {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (f : σ) (c : ℕ) (hd : 0 < δ) :
    ∃ b N : ℕ, u.Capacity o b N ∧
      ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G, ∃ F : ℕ,
        ∀ᶠ n in atTop, ThreeTestsWeighted r analytic (anchor G f (Stage.portion ε n))
          marks n c b B N F (recordCost G δ b) δ := by
  obtain ⟨b,N,h⟩ := u.capacity o
  obtain ⟨s,hs,available⟩ := ((eventually_gt_atTop 0).and
    (reuse_selectionWeighted r analytic moves np f (Stage.portion_growth u.pos)
      hd (recordCost G δ b) B)).exists
  letI : NeZero s := ⟨hs.ne'⟩
  obtain ⟨ℓ,marks,_,test⟩ := (available c b).exists
  exact ⟨b,N,h,s,inferInstance,fun i => ⟨ℓ+1,marks i⟩,test N⟩

omit [NeZero s] in
theorem visible_exposed (s : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Cylinder.count (Tickets s) ≤ n ∧
      Cylinder.count (((Clock.Dial (Nat.sqrt n) (Stage.portion ε n)) × (Bool × Fin u.J)) ×
        Gate.Index u.M u.J) ≤ δ/4*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Cylinder.count (Tickets s))),
    Stage.exposed_count hd (Bool × Fin u.J) (Gate.Index u.M u.J)] with n fixed small
  exact ⟨fixed,small _ (Nat.sqrt_le_self n) _ (Stage.portion_le u.small n)⟩

set_option maxHeartbeats 750000 in
theorem visible_price {C : ℝ} (timed : u.Timely marks n C) :
    u.a * (u.width*(n:ℝ)) ≤ Dictionary.price (S).ν id := by
  rw [← u.sum_width, mul_add]
  refine le_trans ?_ (Stage.rate ρ γ ξ f g d marks P H₁ U (t := Nat.sqrt n)
    (j := Stage.portion ε n) ι)
  exact add_le_add (u.p.restart_info u.nn n u.B₀) timed.stage.small.price

end Plan
end CutOverlaps.History.Trial
end

/-! A fixed choice of markers controls all rows on the same subsequence, independently of the old-word recovery error. -/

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
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

variable {δ : ℝ}

variable {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Weights n (p n)) (length : ℕ → ℕ)
    {N : ℕ → ℕ} (hn : ∀ i, 0 < N i) (hm : ∀ i, 0 < length (N i))

set_option maxHeartbeats 1500000 in
theorem visible_rows {c F b H : ℕ} {τ : ℝ} (geom : Stage.Geometry G K f g)
    (short : ∀ i, (r.piece i).length ≤ A)
    (copies : ∀ᶠ n in atTop, length n ≤ B*n) (grows : Tendsto N atTop atTop)
    (cap : u.Capacity o b H) (tol : δ ≤ ε) (hd : 0 < δ) (ht : 0 < τ)
    (test : ∀ᶠ n in atTop, Cylinder.ThreeTestsWeighted r analytic
      (Cylinder.anchor G f (Stage.portion ε n)) marks n c b B H F (recordCost G δ b) δ) :
    let z := fun i => u.sample f g marks (N i)
    let q := fun i => (z i).drawWeighted r analytic inv (valid (N i)) (hn i) (hm i)
    let L := fun i => (z i).packetLabelWeighted r analytic inv (valid (N i)) (hn i) (hm i) c
    RowChecks q N L δ τ := by
  intro z q L
  obtain ⟨C,timely⟩ := u.timely marks
  have rows : ∀ᶠ i in atTop,
      Clock.Prepared G (q i) f g H (N i) (Nat.sqrt (N i)) (Stage.portion ε (N i)) ∧
      ∀ {l : ℕ} (R : Word (q i).A l → ℕ), Clock.report (q i) R (F*l*N i) →
        Clock.FromRight (q i) (L i) R (δ*l*N i) := by
    filter_upwards [grows.eventually test,grows.eventually timely,
      grows.eventually (u.visible_exposed s hd),grows.eventually copies]
      with i tested h exposed count
    have linear := (u.accounting f g marks h (hn i)).2.1
    exact u.clock_at f g marks r analytic inv (valid (N i)) (hn i) (hm i) tol cap short
      tested exposed.1 exposed.2 h count linear
  exact Stage.three_rows (q := q) (lab := L) (F := F) geom ht grows u.pos
    u.small cap.live (rows.mono fun _ h => h.1) (rows.mono fun _ h => h.2)

end Plan
end CutOverlaps.History.Trial
end

/-! Proposition 4.10.1. A fixed coarse exponent and fixed family of markers work on one subsequence. Both are chosen before the arbitrarily small lower-bound error, and the upper bound holds simultaneously at all depths above a fixed linear threshold. -/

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
    (f g : σ)

variable {δ : ℝ}

variable {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K) {p : ℕ → LipEnd unitInterval → ℝ}
    (valid : ∀ n, G.family.system.Weights n (p n)) (length : ℕ → ℕ)

set_option maxHeartbeats 2100000 in
theorem visible
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (diff : ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x)
    (compact : IsCompact K) (live : K.Nonempty) (thin : (dimH K).toReal < 1)
    (short : ∀ i, (r.piece i).length ≤ A)
    (grow : Tendsto length atTop atTop)
    (bounded : ∀ᶠ n in atTop, length n ≤ B*n)
    (hd : 0 < δ) (start : ℕ) :
    ∃ c ≥ start, ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G,
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ (hn : ∀ i, 0 < N i)
        (hm : ∀ i, 0 < length (N i)) (a : ℕ), ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
        Visible.Labelled (u.sample f g marks (N i)) r analytic inv
          (valid (N i)) (hn i) (hm i) c a (u.a*(u.width*(N i:ℝ))) δ τ := by
  let d := fun n => Cylinder.anchor G f (Stage.portion ε n)
  obtain ⟨j,fast⟩ := exists_nat_gt o.data.lyapunov
  obtain ⟨c,large,N,mono,hn,hm,bill⟩ := Visible.stable G analytic o d length
    ((grow.eventually (eventually_gt_atTop 0)).and bounded) valid (max start (j*B)) hd
  let tol := min δ ε
  have pos : 0 < tol := lt_min hd u.pos
  obtain ⟨b,H,cap,s,inst,marks,F,test⟩ :=
    u.visible_select r analytic moves np f c pos
  let z := fun i => u.sample f g marks (N i)
  let q := fun i => (z i).drawWeighted r analytic inv (valid (N i)) (hn i) (hm i)
  let L := fun i => (z i).packetLabelWeighted r analytic inv (valid (N i)) (hn i) (hm i) c
  have cheap (C : ℕ) : ∀ᶠ i in atTop, Clock.LowCost (q i) (L i) (C*N i) (δ*N i) := by
    filter_upwards [bill C] with i enough
    let a := (z i).targetWeighted r analytic inv (valid (N i)) (hn i) (hm i)
    let v := (z i).copiesWeighted r analytic inv (valid (N i)) (hn i) (hm i)
    let e := (z i).extrasWeighted r analytic inv (valid (N i)) (hn i) (hm i)
    exact enough (q i) a v e
      ((z i).frameWeighted r analytic inv (valid (N i)) (hn i) (hm i))
      ((z i).law_targetWeighted r analytic inv (valid (N i)) (hn i) (hm i))
      ((z i).prior_rowWeighted r analytic inv (valid (N i)) (hn i) (hm i))
  have geom := Clock.geometry analytic diff compact live thin
  have grows := mono.tendsto_atTop
  have rows := u.visible_rows f g marks r analytic inv valid length hn hm
    geom short bounded grows cap (min_le_right δ ε) pos hd test
  obtain ⟨a,pay⟩ := RowChecks.conclusion rows hd grows cheap
  refine ⟨c,(le_max_left _ _).trans large,s,inst,marks,N,mono,hn,hm,a,?_⟩
  intro τ ht
  have past := Visible.recovered o length grow bounded fast
    ((le_max_right _ _).trans large) ht
  obtain ⟨C,timely⟩ := u.timely marks
  filter_upwards [grows.eventually past,grows.eventually timely,pay] with i transfer h fee
  refine Visible.labelled (z i) r analytic inv (valid (N i)) (hn i) (hm i) c
    (u.visible_price f g marks h) (transfer _ _
      ((z i).prior_rowWeighted r analytic inv (valid (N i)) (hn i) (hm i)) (z i).d.val) ?_
  intro v hv
  exact (fee v hv).trans (mul_le_mul_of_nonneg_right
    (by linarith only [show tol ≤ δ from min_le_left _ _]) (Nat.cast_nonneg _))

end Plan
end CutOverlaps.History.Trial
end

/-! Choosing the separated factors directly from the original system. Both length scales, the number of groups and the small-ball exponent loss are fixed before the dimension tolerance. Every sufficiently small positive tolerance is admissible. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

set_option maxHeartbeats 800000 in
theorem choose_family (D : Distortion.Data G.map Line.segment)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (compact : IsCompact K) (live : K.Nonempty) (pre : G.family.system.Preimages K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (A B J₀ : ℕ) (pos : 0 < ε) (small : ε ≤ 1) :
    ∃ B₀ L₀ M C : ℕ, 0 < L₀ ∧ 0 < M ∧
      ∀ η : ℝ, 0 < η → η < (dimH K).toReal/2 → η * size B₀ M L₀ ≤ ε →
        ∃ u : Plan D K A B J₀ ε,
          u.B₀ = B₀ ∧ u.L₀ = L₀ ∧ u.M = M ∧ u.C = C ∧ u.a = (dimH K).toReal-η := by
  have gain := GateGrowth.gate analytic moves np live pre
  let R := max 9 (4+B*A)
  obtain ⟨E,outer⟩ := (Tail.exterior G R).exists
  let C := 2*E+2
  have le : E ≤ C := by unfold C; omega
  have covers : Exterior G R C :=
    ⟨outer.pos.trans le,outer.cost.trans (Nat.cast_le.mpr le),outer.price.trans le⟩
  let d := (dimH K).toReal
  obtain ⟨θ,wide,upper⟩ := exists_between thin
  obtain ⟨acc⟩ := Probe.accuracy (show 0 < ε/10 from by positivity)
    (by linarith only [small]) upper
  obtain ⟨err,he,M,hm,available⟩ := gain (d/2) acc.η (half_pos hd) acc.entropy
  obtain ⟨B₀,_,restart⟩ := Localization.ready analytic J₀ (half_pos hd)
  obtain ⟨H,space⟩ := (Tail.room C hd.le wide acc.beta).exists
  obtain ⟨L₀,long,large,cap,paid,full,rate,⟨scheme⟩⟩ :=
    choose_scale (δ := d/2) analytic hd pos acc he B₀ C H M hm
  obtain ⟨F,deep,budget⟩ := ((eventually_ge_atTop 1).and (cover he (4*(d/2)))).exists
  refine ⟨B₀,L₀,M,C,long,hm,?_⟩
  intro η positive smallLoss budgetLoss
  let a := d-η
  have high : d/2 < a := by unfold a d; linarith only [smallLoss]
  have below : a < d := sub_lt_self _ positive
  have slack : (d-a)*size B₀ M L₀ ≤ ε := by
    rw [show d-a=η by unfold a; ring]
    exact budgetLoss
  have nn := ((half_pos hd).trans high).le
  obtain ⟨p,_⟩ := Tail.alphabet D compact live pre (Or.inr below)
  have stopped := Stage.stopped D p restart high.le (below.trans thin).le
  have lists := Tail.uniform D compact live thin.le covers space full nn below.le
    (slack.trans small)
  obtain ⟨J,ready,L,T,gates⟩ :=
    ((Profile.ready p analytic (half_pos hd).le high).and available).exists
  letI : NeZero J := ⟨(show 0 < J from ready.positive).ne'⟩
  obtain ⟨b₀,link⟩ := link_bound D L T
  have prepared := Assembly.prepare p L T analytic ready he.le link hm long gates B₀
  exact ⟨{ pos := pos
           small := small
           θ := θ
           acc := acc
           B₀ := B₀
           H := H
           L₀ := L₀
           M := M
           J := J
           F := F
           R := R
           E := E
           C := C
           b₀ := b₀
           δ := d/2
           err := err
           a := a
           p := p
           L := L
           T := T
           scheme := scheme
           live := half_pos hd
           good := he
           active := hm
           long := long
           large := large
           cap := cap
           first := le_max_left _ _
           last := le_max_right _ _
           outer := outer
           bound := le_rfl
           paid := paid
           rate := rate
           deep := deep
           wide := budget
           nn := nn
           slack := slack
           stopped := stopped
           prepared := prepared
           lists := lists },rfl,rfl,rfl,rfl,rfl⟩

end CutOverlaps.History.Trial
end

/-! The base label on a fixed subsequence of actual products. This formulation starts at the original analytic system, takes arbitrary nonnegative finite target probabilities, and allows any diverging, at most linear number of old words. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

theorem small_loss {d : ℝ} (hd : 0 < d) (pos : 0 < ε) (W : ℕ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < d/2 ∧ η*W ≤ ε := by
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,lim.eventually_lt_const (half_pos hd),
    lim.eventually_lt_const (div_pos pos (show 0 < (W:ℝ)+1 by positivity))] with η h y t
  have le := (lt_div_iff₀ (by positivity : 0 < (W:ℝ)+1)).mp t
  change 0 < η at h
  exact ⟨h,y,by linarith only [le,h]⟩

set_option maxHeartbeats 1300000 in
theorem base_label
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    (f : σ) (o : Source K) (r : Original G o)
    {p : ℕ → LipEnd unitInterval → ℝ} (valid : ∀ n, G.family.system.Weights n (p n))
    (length : ℕ → ℕ) (grow : Tendsto length atTop atTop)
    (bounded : ∀ᶠ n in atTop, length n ≤ B*n)
    (pos : 0 < ε) (small : ε < 1/2) :
    ∃ (D : Distortion.Data G.map Line.segment) (A : ℕ) (g : σ) (B₀ L₀ M : ℕ),
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ u : Plan D K A B 1 ε,
        u.B₀ = B₀ ∧ u.L₀ = L₀ ∧ u.M = M ∧ u.a = (dimH K).toReal-η ∧
        ∀ δ : ℝ, 0 < δ → ∀ start : ℕ,
          ∃ c ≥ start, ∃ s : ℕ, ∃ _ : NeZero s, ∃ marks : Fin s → Piece G,
            ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ (hn : ∀ i, 0 < N i)
              (hm : ∀ i, 0 < length (N i)) (a : ℕ), ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
              Visible.Labelled (u.sample f g marks (N i)) r analytic inv
                (valid (N i)) (hn i) (hm i) c a
                (((dimH K).toReal-η)*(u.width*(N i:ℝ))) δ τ := by
  obtain ⟨D⟩ := Jet.data G.mapsTo analytic (Markers.interval G analytic).slope
  obtain ⟨g,diff⟩ := Stage.different G f moves
  obtain ⟨A,short⟩ := r.short
  obtain ⟨B₀,L₀,M,C,_,_,family⟩ := choose_family D analytic compact live pre hd thin
    moves np A B 1 pos (by linarith only [small])
  refine ⟨D,A,g,B₀,L₀,M,?_⟩
  filter_upwards [small_loss hd pos (size B₀ M L₀)] with η loss
  obtain ⟨u,b,l,m,_,rate⟩ := family η loss.1 loss.2.1 loss.2.2
  refine ⟨u,b,l,m,rate,?_⟩
  intro δ hδ start
  rw [← rate]
  exact u.visible f g r analytic inv valid length moves np diff compact live thin
    short grow bounded hδ start

end CutOverlaps.History.Trial
end
