import CutOverlaps.RotationBook
import CutOverlaps.RotationVisit

/-! Precompose an affine test with the prefix similarity. Its value
at a remaining translation is the original value at the whole word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

def pull (s : A → RatioMark K) (c : A → Space K) (k : ℕ) (x : Path A) (u : Form K) :
    Form K :=
  (Probe.apply u (Natural.B s c k x),
    (multiply s k x).ratio • (u.2.comp (multiply s k x).unitaryPart.toLinearIsometry.toContinuousLinearMap))

theorem linear (k : ℕ) (x : Path A) (u : Form K) (v : Space K) :
    (pull s c k x u).2 v = (multiply s k x).ratio • u.2 ((multiply s k x).unitaryPart v) := rfl

theorem silent_pull (v : invariant s V) (quiet : silent V u) (k : ℕ) (x : Path A) :
    silent V (pull s c k x u) := by
  intro q hq
  rw [linear]
  have inside : (multiply s k x).unitaryPart q ∈ V := by
    apply (MetricCode.kernel V _).mp
    rw [←spin_apply,rotate v,kills V hq,map_zero]
  rw [quiet _ inside,smul_zero]

theorem split (s : A → RatioMark K) (c : A → Space K) (k n : ℕ) (x : Path A) :
    Natural.B s c (k+n) x = Natural.B s c k x +
      (multiply s k x).act (Natural.B s c n (MobiusOverlaps.Cuts.shift k x)) := by
  rw [Natural.B,Affine.split,←RatioMark.act_word]

theorem value (s : A → RatioMark K) (c : A → Space K) (k n : ℕ) (x : Path A) (u : Form K) :
    Probe.apply u (Natural.B s c (k+n) x) =
      Probe.apply (pull s c k x u) (Natural.B s c n (MobiusOverlaps.Cuts.shift k x)) := by
  rw [split,Probe.apply,Probe.apply,linear,RatioMark.act_unitary,map_add,map_smul,←add_assoc]
  rfl

theorem pull_known (u : Form K) (same : block 0 k y = block 0 k x) :
    pull s c k y u = pull s c k x u := by
  rw [pull,pull,multiply_depends _ _ same,Natural.same_translation same]


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! Prefix precomposition cannot collapse the test by more than
twice the inverse contraction ratio. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

theorem column (s : A → RatioMark K) (c : A → Space K) (k : ℕ) (x : Path A) (u : Form K) :
    (multiply s k x).ratio * ‖u.2‖ ≤ ‖(pull s c k x u).2‖ := by
  let q := multiply s k x
  have eq : q.ratio * ‖u.2‖ = ‖q.ratio • u.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg q.pos.le]
  rw [eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have le := (pull s c k x u).2.le_opNorm (q.unitaryPart.symm v)
  rw [linear,q.unitaryPart.symm.norm_map,q.unitaryPart.apply_symm_apply] at le
  exact le

include norm in
theorem lower (k : ℕ) (x : Path A) (u : Form K) :
    (multiply s k x).ratio * ‖u‖ ≤ 2 * ‖pull s c k x u‖ := by
  let q := multiply s k x
  let w := pull s c k x u
  have v : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have l : q.ratio * ‖u.2‖ ≤ ‖w‖ := (column s c k x u).trans (le_max_right _ _)
  have len := (u.2.le_opNorm (Natural.B s c k x)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Layout.unit s c norm k x))
  have tri : ‖u.1‖ ≤ ‖w.1‖ + ‖u.2‖ := by
    have eq : u.1 = w.1 - u.2 (Natural.B s c k x) := (add_sub_cancel_right _ _).symm
    exact (congrArg (fun z => ‖z‖) eq).le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl len))
  change q.ratio * max ‖u.1‖ ‖u.2‖ ≤ 2*‖w‖
  rw [mul_max_of_nonneg _ _ q.pos.le]
  refine max_le ?_ (l.trans (by linarith only [norm_nonneg w]))
  calc
    _ ≤ q.ratio * (‖w.1‖ + ‖u.2‖) := mul_le_mul_of_nonneg_left tri q.pos.le
    _ ≤ _ := by linarith only [l,v,mul_le_of_le_one_left (norm_nonneg w.1) q.small]


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! One fixed block works simultaneously on every normalized
affine test. The same block makes every later change small. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

theorem normalize (quiet : silent V u) (pos : 0 < ‖u‖) :
    ‖u‖⁻¹ • u ∈ Probe.box V (size K) := by
  have eq : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']
  refine ⟨by rw [eq]; norm_num,?_,?_⟩
  · rw [eq,Probe.size]
    exact le_add_of_nonneg_left (by unfold extent; positivity)
  intro y hy
  change ‖u‖⁻¹ • u.2 y = 0
  rw [quiet _ hy,smul_zero]

theorem denormalize (pos : 0 < ‖u‖) {y : Space K}
    (le : a ≤ ‖Probe.apply (‖u‖⁻¹ • u) y‖) : a*‖u‖ ≤ ‖Probe.apply u y‖ := by
  have eq : Probe.apply (‖u‖⁻¹ • u) y = ‖u‖⁻¹ • Probe.apply u y := by
    rw [Probe.apply,Probe.apply,smul_add]
    rfl
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_eq_div,le_div_iff₀ pos] at le
  exact le

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

structure Ready (V : Plane K) (a : ℝ) (b : ℕ) : Prop where
  positive : 0 < a
  length : 0 < b
  small : ∀ x, (multiply s b x).ratio ≤ a/4
  good : ∀ u : Form K, silent V u → 0 < ‖u‖ →
    ∃ S, a ≤ p.law.real S ∧ ∀ y ∈ S, a/2 * ‖u‖ ≤ ‖Probe.apply u (Natural.B s c b y)‖

theorem ready (hp : p.Positive) (span : full V (Natural.code r norm)) :
    ∃ a b, Ready (s:=s) (c:=c) p V a b := by
  obtain ⟨a,pa,H,cover⟩ := finite_probe r norm p hp span
  obtain ⟨b,⟨late,small⟩,pb⟩ := (((Book.absorbs r.positive H).and
    ((Book.decay r.positive 1).eventually_lt_const (by positivity : 0 < a/4))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨a,b,pa,pb,fun x => ?_,fun u quiet pos => ?_⟩
  · rw [ratio_time]
    rw [one_mul] at small
    exact (tolerance_anti (Natural.duration r b x).1).trans small.le
  obtain ⟨S,cheap,see⟩ := cover _ (normalize quiet pos)
  refine ⟨S,cheap,fun y hy => denormalize pos ?_⟩
  exact (see y hy b (late.trans (Natural.duration r b y).1)).1


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! Once a block has succeeded, no continuation can undo it. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

theorem variation (u : Form K) (x y : Space K) :
    dist (Probe.apply u x) (Probe.apply u y) ≤ ‖u‖ * dist x y := by
  rw [Probe.apply,Probe.apply,dist_add_left,dist_eq_norm,←map_sub,dist_eq_norm]
  exact (u.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (show ‖u.2‖ ≤ ‖u‖ from le_max_right _ _) (norm_nonneg _))

include norm in
theorem further (le : b ≤ m) (x : Path A) :
    dist (Natural.B s c b x) (Natural.B s c m x) ≤ (multiply s b x).ratio := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [split,dist_comm,dist_self_add_left,Layout.scaled_difference]
  exact mul_le_of_le_one_right (multiply s b x).pos.le (Layout.unit s c norm _ _)

include norm in
theorem persists (le : b ≤ m) (small : (multiply s b x).ratio ≤ a/4)
    (hit : a/2*‖u‖ ≤ ‖Probe.apply u (Natural.B s c b x)‖) :
    a/4*‖u‖ ≤ ‖Probe.apply u (Natural.B s c m x)‖ := by
  have pay := (variation u _ _).trans (mul_le_mul_of_nonneg_left
    ((further norm le x).trans small) (norm_nonneg _))
  have cut := (norm_sub_norm_le _ _).trans (show
    ‖Probe.apply u (Natural.B s c b x) - Probe.apply u (Natural.B s c m x)‖ ≤ ‖u‖*(a/4)
      by rwa [←dist_eq_norm])
  linarith only [cut,hit]


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! At each deterministic block start pull the probe back through
the already seen prefix. This makes a valid adaptive trial. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def seen (s : A → RatioMark K) (c : A → Space K) (u : Form K) (b : ℕ) (a : ℝ) (i : ℕ) :=
  {x | a/2*‖pull s c (b*i) x u‖ ≤ ‖Probe.apply u (Natural.B s c (b*(i+1)) x)‖}

omit [Nonempty A] in
theorem decided (s : A → RatioMark K) (c : A → Space K) (u : Form K) (b : ℕ) (a : ℝ) (i : ℕ) :
    Forecast.fixed (words A (b*(i+1))) (seen s c u b a i) := by
  intro x hx y hy
  have short := Visit.nested (Nat.mul_le_mul_left b (Nat.le_succ i)) x hy
  rw [seen,mem_setOf_eq,pull_known u (show block 0 (b*i) y = block 0 (b*i) x from short),
    Natural.same_translation (show block 0 (b*(i+1)) y = block 0 (b*(i+1)) x from hy)]
  exact hx

include norm in
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem pulled_pos (pu : 0 < ‖u‖) (n : ℕ) (x : Path A) : 0 < ‖pull s c n x u‖ := by
  have h := (mul_pos (multiply s n x).pos pu).trans_le (lower norm n x u)
  exact pos_of_mul_pos_right h (by norm_num)

include norm in
omit [Nonempty A] in
theorem trial (v : invariant s V) (q : Ready (s:=s) (c:=c) p V a b)
    (quiet : silent V u) (pu : 0 < ‖u‖) : Visit.trial p b a (seen s c u b a) := by
  intro i
  refine ⟨decided _ _ _ _ _ _,fun x => ?_⟩
  obtain ⟨S,big,ok⟩ := q.good _ (silent_pull v quiet (b*i) x) (pulled_pos norm pu _ _)
  refine ⟨S,big,fun y hy => ?_⟩
  have same : block 0 b (MobiusOverlaps.Cuts.shift (b*i:ℕ) (joinAt (b*i) (x,y))) =
      block 0 b y := funext fun _ => fresh_tail _ _ _ _ (by omega)
  rw [seen,mem_setOf_eq,Nat.mul_succ,value,pull_known u (front_block _ _ _),
    Natural.same_translation same]
  exact ok y hy


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! Pull the successful test back to the original coordinates.
The cost is bounded by the maximum loss of the first bN letters. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

def guarantee (a : ℝ) (n : ℕ) := a/8*tolerance (r.hi*n)

include norm in
theorem enough (pa : 0 < a) (le : k ≤ n) (x : Path A) (u : Form K) :
    guarantee r a n * ‖u‖ ≤ a/4*‖pull s c k x u‖ := by
  have clock := (Natural.duration r k x).2.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (r.positive.trans_le r.ordered).le)
  have small : tolerance (r.hi*n) ≤ (multiply s k x).ratio := by
    rw [ratio_time]
    exact tolerance_anti clock
  have d := (mul_le_mul_of_nonneg_right small (norm_nonneg u)).trans (lower norm k x u)
  rw [guarantee]
  linarith only [mul_le_mul_of_nonneg_left d pa.le]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

include norm in
omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem force (q : Ready (s:=s) (c:=c) p V a b) (early : i < N) (late : b*N ≤ m)
    (hit : x ∈ seen s c u b a i) :
    guarantee r a (b*N) * ‖u‖ ≤ ‖Probe.apply u (Natural.B s c m x)‖ := by
  have room := (Nat.mul_le_mul_left b (show i+1 ≤ N from early)).trans late
  rw [Nat.mul_succ] at room
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show b*i ≤ m by omega)
  rw [seen,mem_setOf_eq,Nat.mul_succ,value] at hit
  rw [eq,value]
  exact (enough r norm q.positive (Nat.mul_le_mul_left _ early.le) x u).trans
    (persists norm (by omega) (q.small _) hit)


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! A common, prefix-measurable restriction gives an exponential
small-ball bound for every silent affine test, simultaneously at
all terminal lengths. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def miss (s : A → RatioMark K) (c : A → Space K) (m : ℕ) (d : ℝ) (u : Form K) :=
  {x | ‖Probe.apply u (Natural.B s c m x)‖ < d * ‖u‖}

omit [Nonempty A] in
theorem miss_meas (s : A → RatioMark K) (c : A → Space K) (m : ℕ) (d : ℝ) (u : Form K) :
    MeasurableSet (miss s c m d u) := by
  apply Angles.cells_measurable (words A m)
  intro x hx y hy
  rw [miss,mem_setOf_eq,Natural.same_translation (show block 0 m y = block 0 m x from hy)]
  exact hx

include norm in
theorem restriction (v : invariant s V) (q : Ready (s:=s) (c:=c) p V a b) (ph : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∃ G, Forecast.fixed (words A (b*N)) G ∧
      p.law.real Gᶜ ≤ η ∧ ∀ m ≥ b*N, ∀ u : Form K, silent V u →
        p.law.real (G ∩ miss s c m (guarantee r a (b*N)) u) ≤ tolerance (d*N) := by
  obtain ⟨d,pd,use⟩ := Visit.independent p q.positive ph b
  refine ⟨d,pd,fun N pn => ?_⟩
  obtain ⟨G,fix,good,ok⟩ := use N pn
  refine ⟨G,fix,good,fun m late u quiet => ?_⟩
  rcases (norm_nonneg u).eq_or_lt with zero|live
  · have empty : miss s c m (guarantee r a (b*N)) u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      rw [miss,mem_setOf_eq,←zero,mul_zero] at hx
      exact (norm_nonneg _).not_gt hx
    rw [empty,inter_empty,measureReal_empty]
    exact (tolerance_pos _).le
  refine ok _ (trial norm p v q quiet live) _ (fix.meas.inter (miss_meas _ _ _ _ _))
    inter_subset_left ?_
  exact fun i hi x hx hit => (not_lt.mpr (force r norm p q hi late hit)) hx.2


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! A sufficiently small linear number of probes works at any
prescribed positive loss exponent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}

theorem times (pa : 0 < a) (pb : 0 < b) (pe : 0 < ε) (pd : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ b*N ≤ h ∧
      tolerance (ε*h) ≤ guarantee r a (b*N) ∧ tolerance (D*N) ≤ tolerance (d*h) := by
  obtain ⟨L,large,cap⟩ := ((eventually_ge_atTop b).and
    (Book.absorbs (half_pos pe) (r.hi*b))).exists
  have pl := pb.trans_le large
  refine ⟨D/(2*L),by positivity,?_⟩
  filter_upwards [Book.rounded pl pe (le_refl (0:ℝ)),
    (Book.decay (half_pos pe) 1).eventually_lt_const (by positivity : 0 < a/8)] with h good small
  let N := h/L
  have upper : L*N ≤ h := Nat.mul_div_le _ _
  have lower : h ≤ 2*(L*N) := good.2.1
  refine ⟨N,good.1,(Nat.mul_le_mul_right _ large).trans upper,?_,?_⟩
  · have le : r.hi*↑(b*N) ≤ ε/2*h := by
      rw [Nat.cast_mul,←mul_assoc]
      refine (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)).trans ?_
      rw [mul_assoc,←Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr upper) (half_pos pe).le
    rw [one_mul] at small
    have eq : tolerance (ε*h) = tolerance (ε/2*h)*tolerance (ε/2*h) := by
      rw [←Grid.tolerance_add,show ε/2*h+ε/2*h = ε*h by ring]
    rw [eq,guarantee]
    exact mul_le_mul small.le (tolerance_anti le) (tolerance_pos _).le (by positivity)
  apply tolerance_anti
  have le : (h:ℝ) ≤ 2*(L*N : ℝ) := by exact_mod_cast lower
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left le pd.le]


end Strike
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform anti-concentration of affine differences at the
translation of a long random word. The only common deletion is
known at the prescribed prefix length, well before the endpoint. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Strike
open Probe Independent
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {u z : Form K} {n m k b i j h N : ℕ} {a D η ε : ℝ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def Uniform (s : A → RatioMark K) (c : A → Space K) (V : Plane K) (ε η : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℕ in atTop, ∃ G, Forecast.fixed (words A h) G ∧
    p.law.real Gᶜ ≤ η ∧ ∀ m ≥ h, ∀ u : Form K, silent V u →
      p.law.real (G ∩ miss s c m (tolerance (ε*h)) u) ≤ tolerance (d*h)

theorem of_span (hp : p.Positive) (span : full V (Natural.code r norm))
    (v : invariant s V) (pe : 0 < ε) (ph : 0 < η) : Uniform p s c V ε η := by
  obtain ⟨a,b,q⟩ := ready r norm p hp span
  obtain ⟨D,pd,works⟩ := restriction r norm p v q ph
  obtain ⟨d,pos,cut⟩ := times r q.positive q.length pe pd
  refine ⟨d,pos,?_⟩
  filter_upwards [cut] with h hh
  obtain ⟨N,pn,early,big,small⟩ := hh
  obtain ⟨G,fix,good,ok⟩ := works N pn
  refine ⟨G,fix.mono (Visit.nested early),good,fun m late u quiet => ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top p.law _)).trans
    ((ok m (early.trans late) u quiet).trans small)
  exact fun _ hx => ⟨hx.1,lt_of_lt_of_le hx.2 (mul_le_mul_of_nonneg_right big (norm_nonneg u))⟩


end Strike
end CutOverlaps.Dictionary.MetricCode
end
