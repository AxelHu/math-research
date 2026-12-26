import CutOverlaps.CoastProfiles
import DistinctPressure.WalkGraph
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The two interpolation terms separately consume at most a quarter
of the transported displacement. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}
variable {D θ : ℝ} {P r' : ℕ}

namespace Fixed

variable (a : Fixed e D)
include a

theorem data_term (P L T K : ℕ) (hk : K = P*L+a.S) :
    a.N * interpolation e D T K ^ a.N * threshold e a.N T K ≤
      (1/4:ℝ)*(e^K*level P L) := by
  have pos := a.pos
  calc
    _ = ((a.N:ℝ) * amplification e D ^ a.N * (1/2:ℝ)^a.S)*(e^K*level P L) := by
      unfold threshold interpolation loss level
      rw [pow_add e ((T+K)*a.N) K, pow_mul e (T+K), div_pow,
        show (1/2:ℝ)^K = (1/2:ℝ)^(P*L) * (1/2:ℝ)^a.S by rw [hk,pow_add]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right a.coeff (by unfold level; positivity)

theorem remainder (P L K : ℕ) (hk : K = P*L+a.S) :
    ((2/e) * width e D K)^a.N * 1 ≤ (1/4:ℝ) * (e^K*level P L) := by
  have pos := a.pos
  have hd := zero_lt_one.trans_le a.big
  calc
    _ = ((2/e)*D)^a.N * ((1-e)^a.N)^K := by
      unfold width
      rw [mul_one,← mul_assoc,mul_pow,pow_right_comm]
    _ ≤ amplification e D ^ a.N * (e*(1/2))^K := by
      have h := sub_nonneg.mpr a.small.le
      have amp := zero_lt_one.trans_le (amplify pos a.big)
      gcongr
      · exact le_add_of_nonneg_left zero_le_one
      exact a.decay
    _ = (amplification e D ^ a.N * (1/2:ℝ)^a.S)*(e^K*level P L) := by
      rw [mul_pow,show (1/2:ℝ)^K = (1/2:ℝ)^(P*L) * (1/2:ℝ)^a.S by rw [hk,pow_add]]
      unfold level
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a.small_factor (by unfold level; positivity)

theorem cutoff (P L T K : ℕ) (hk : K = P*L+a.S) :
    a.N * interpolation e D T K ^ a.N * threshold e a.N T K +
      ((2/e) * width e D K)^a.N * 1 < e^K*level P L := by
  have pos := a.pos
  have p : 0 < e^K*level P L := by unfold level; positivity
  linarith only [a.data_term P L T K hk,a.remainder P L K hk,p]

end Fixed

end CutOverlaps.Canopy
end

/-! Ceilings in the two length parameters cost only a constant.
The precision loss is linear in H + 1/θ. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}
variable {D θ : ℝ} {P r' : ℕ}

def layers (H : ℝ) := ⌈H⌉₊+1
def steps (r N : ℕ) (θ : ℝ) := ⌈(r:ℝ)*N/θ⌉₊+1

theorem layer_gt (H : ℝ) : H < layers H := by
  unfold layers
  push_cast
  exact lt_add_of_le_of_pos (Nat.le_ceil H) zero_lt_one

theorem step_cost (ht : 0 < θ) (r N : ℕ) : (r:ℝ)*N ≤ θ * steps r N θ := by
  apply (div_le_iff₀' ht).mp
  unfold steps
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

def precision (W N T K : ℕ) := K + W * (loss N T K + 1)

def multiplier (P N S W r : ℕ) : ℝ :=
  let A := (r:ℝ)*N+2
  let B := (P:ℝ)*3+S
  B+W*((A+B)*N+B+1)+1

theorem multiplier_pos (P N S W r : ℕ) : 0 < multiplier P N S W r := by
  unfold multiplier
  dsimp
  positivity

theorem precision_bound (P N S W r : ℕ) (ht : 0 < θ) (hH : 1 ≤ H) :
    (precision W N (steps r N θ) (P*layers H+S) : ℝ) ≤
      multiplier P N S W r * (H + 1/θ) := by
  let X := H + 1/θ
  let A := (r:ℝ)*N+2
  let B := (P:ℝ)*3+S
  have p : 0 < 1/θ := by positivity
  have lt : 1 ≤ X := hH.trans (le_add_of_nonneg_right p.le)
  have hi : H ≤ X := le_add_of_nonneg_right p.le
  have hi' : 1/θ ≤ X := le_add_of_nonneg_left (zero_le_one.trans hH)
  have l : (layers H:ℝ) ≤ 3*X := by
    unfold layers
    push_cast
    linarith only [hi,lt,Nat.ceil_lt_add_one (zero_le_one.trans hH)]
  have t : (steps r N θ:ℝ) ≤ A * X := by
    have bound := Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ)*N/θ by positivity)
    have prod := mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ (r:ℝ)*N)
    unfold steps A
    rw [← mul_div_assoc, mul_one] at prod
    push_cast
    linarith only [prod,lt,bound]
  have k : (↑(P*layers H+S):ℝ) ≤ B * X := by
    push_cast
    unfold B
    linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) P),
      mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg (α:=ℝ) S)]
  calc
    _ ≤ B*X+(W:ℝ)*((A*X+B*X)*N+B*X+X) := by
      unfold precision loss
      push_cast at k ⊢
      gcongr
    _ ≤ multiplier P N S W r * X := by
      change _ ≤ (B + W*((A+B)*N+B+1)+1)*X
      linarith only [lt]

theorem precision_error (cost : ℝ) (m : ℕ) (h : (m:ℝ) ≤ cost) :
    (2:ℝ)^(-cost) ≤ (1/2:ℝ)^m := by
  rw [one_div,inv_pow,←Real.rpow_natCast,←Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

theorem Fixed.reserve (a : Fixed e D) (T K : ℕ) :
    4*((1/2:ℝ)^precision a.W a.N T K) ≤ e*(threshold e a.N T K / 2) := by
  have p := a.pos
  have le : (1/2:ℝ)^a.W ≤ e := a.digits.trans (by linarith)
  rw [precision,pow_add,pow_mul,pow_succ]
  calc
    _ ≤ 4*((1/2:ℝ)^K*(e^(loss a.N T K)*(e/8))) := by
      have dig := a.digits
      gcongr
    _ = _ := by unfold threshold; ring

end CutOverlaps.Canopy
end

/-! A quiet point stays quiet as long as its disk is allowed. A high
cluster is transported together with the displaced witness, and
the separation of images of distinct disks protects packed counts. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

namespace Geometry

variable {θ : ℝ} {r' : ℕ}
    (q : Geometry Ω J A b g)
    (w : Schedule q.e q.D H θ ε q.P r')

variable (hf : Good Ω J H q.e f) (edge : Edge A b g s ε f h)

include hf edge in
theorem transport {x : ℂ} (hi : i ≠ b s) (hx : x ∈ A.disk i 0) :
    2*q.e*‖f x-x‖-ε ≤ ‖h (g s x)-g s x‖ ∧
    ‖h (g s x)-g s x‖ ≤ ε + (1-q.e)*‖f x-x‖ := by
  have moved := A.thick i hx (hf.small x (q.raw.inside i hx))
  have est := q.bounds s i hi (f x) moved x (A.disk_mono i q.pos.le hx)
  constructor
  · have tri := norm_sub_le_norm_sub_add_norm_sub (g s (f x)) (h (g s x)) (g s x)
    rw [norm_sub_rev (g s (f x)) (h (g s x))] at tri
    linarith only [est.1,edge i hi x hx,tri]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (edge i hi x hx) est.2)

include hf edge in
theorem quiet_point {x : ℂ} (hi : i ≠ b s) (hx : w.quietAt f A i x) :
    w.quietAt h A s (g s x) := by
  refine ⟨q.raw.image s i hi hx.1,(q.transport hf edge hi hx.1).2.trans ?_⟩
  have p := mul_pos q.pos w.quiet
  have le := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr q.small.le)
  linarith only [p,w.move,le]

include hf edge in
theorem low_step : Advances (w.low f A) (w.low h A) w.t.low (b s) s := by
  rintro i hi k _ ⟨x,hx,cold⟩
  refine ⟨g s x,q.raw.image s i hi hx,(q.transport hf edge hi hx).2.trans ?_⟩
  rw [pow_succ']
  have le := mul_le_mul_of_nonneg_left cold (sub_nonneg.mpr q.small.le)
  linarith only [le,w.move]

include hf edge in
theorem high_step : Advances (w.high f A) (w.high h A) w.t.high (b s) s := by
  rintro i hi k hk ⟨x,hx,moved,cluster⟩
  have lip (z) (hz : z ∈ A.disk i 0) (u) (hu : u ∈ A.disk i 0) :=
    q.bounds s i hi z (A.disk_mono i q.pos.le hz) u (A.disk_mono i q.pos.le hu)
  refine ⟨g s x,q.raw.image s i hi hx,?_,?_⟩
  · have p : 0 ≤ level q.P w.L := by unfold level; positivity
    have faint := w.faint.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one q.pos.le q.small.le hk.le) p)
    have le := q.transport hf edge hi hx
    have move := mul_le_mul_of_nonneg_left
      (show w.σ/2 ≤ q.e^k*level q.P w.L by linarith only [faint,w.quiet]) q.pos.le
    have hi' := mul_le_mul_of_nonneg_left moved q.pos.le
    rw [pow_succ']
    linarith only [le.1,move,hi',w.move]
  rw [←Nat.add_assoc,gap_step]
  apply cluster.map (g s) q.pos
  · intro z hz
    have good := q.quiet_point w hf edge hi (x := z) ⟨hz.1,hz.2.1⟩
    refine ⟨good.1,good.2,(lip z hz.1 x hx).2.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left hz.2.2 (sub_nonneg.mpr q.small.le)).trans
    unfold width
    rw [pow_succ']
    exact le_of_eq (mul_left_comm _ _ _)
  intro z hz u hu
  have p := mul_nonneg q.pos.le (norm_nonneg (z-u))
  linarith only [(lip z hz.1 u hu.1).1,p]

include hf edge in
theorem carry [Fintype κ] (hh : Good Ω J H q.e h)
    (short : ¬ Active (w.high h A) w.t.high) :
    Carries (w.count f A) (w.count h A) w.t.scale (b s) s := by
  intro k hk
  let L := Finset.univ.erase (b s)
  have ne (i) (hi : i ∈ L) : i ≠ b s := (Finset.mem_erase.mp hi).1
  have sum : ∑ i ∈ L, w.count f A i k ≤ w.count h A s (k+1) := by
    apply pack_transfer (w.quietAt f A) (w.quietAt h A s) (g s) L (gap_pos q.pos _)
    · exact fun i hi _ hx => q.quiet_point w hf edge (ne i hi) hx
    · intro i hi x hx y hy sep
      rw [gap_step]
      refine (mul_le_mul_of_nonneg_left sep q.pos.le).trans ?_
      have le := q.bounds s i (ne i hi) x (A.disk_mono i q.pos.le hx.1)
        y (A.disk_mono i q.pos.le hy.1)
      linarith only [le.1,mul_nonneg q.pos.le (norm_nonneg (x-y))]
    · intro i hi j hj different x hx y hy
      exact (mul_le_of_le_one_right q.pos.le (pow_le_one₀ q.pos.le q.small.le)).trans
        (q.gap s i j (ne i hi) (ne j hj) different x hx.1 y hy.1)
    exact q.short w hh s short hk
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (b s)),add_comm]
  exact Nat.add_le_add_left sum _

include hf edge in
theorem step [Fintype κ] (hh : Good Ω J H q.e h) :
    (w.profile f A).Step (w.profile h A) w.t (b s) s :=
  ⟨q.high_step w hf edge,q.carry w hf edge hh,q.low_step w hf edge⟩

end Geometry

end CutOverlaps.Canopy
end

/-! Assemble the scale schedule. A factor of four in the error
is reserved here for the measurable discretization. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}
variable {D θ : ℝ} {P r' : ℕ}

def tolerance (C H θ : ℝ) := (2:ℝ)^(-(C*(H + 1/θ)))

theorem tolerance_pos (C H θ : ℝ) : 0 < tolerance C H θ :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem target {C : ℝ} (pc : 0 < C) (hH : 1 ≤ H) (pt : 0 < θ) (ht : θ ≤ 1) :
    (2:ℝ)^(-C*(H+1)/θ) ≤ tolerance C H θ := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ pt).mpr
  have h := mul_le_of_le_one_right (zero_le_one.trans hH) ht
  have e : (1/θ)*θ = 1 := div_mul_cancel₀ _ pt.ne'
  linarith only [mul_le_mul_of_nonneg_left h pc.le,congrArg (C * ·) e]

theorem Fixed.schedule (a : Fixed e D) (P r : ℕ) (hH : 1 ≤ H) (pt : 0 < θ)
    (he : ε ≤ 4*tolerance (multiplier P a.N a.S a.W r) H θ) :
    Nonempty (Schedule e D H θ ε P r) := by
  let K := P*layers H+a.S
  let T := steps r a.N θ
  let σ := threshold e a.N T K
  have err : ε ≤ e*(σ/2) := by
    apply he.trans
    apply le_trans _ (a.reserve T K)
    exact mul_le_mul_of_nonneg_left
      (precision_error _ _ (precision_bound P a.N a.S a.W r pt hH)) (by norm_num)
  obtain ⟨low,_,late⟩ := power_cut (sub_nonneg.mpr a.small.le) (sub_lt_self 1 a.pos)
    (half_pos (a.positive T K))
  exact ⟨⟨⟨K,T,a.N,low⟩,layers H,σ,interpolation e D T K,layer_gt H,a.size,
    Nat.succ_pos _,step_cost pt r a.N,a.positive _ _,err,a.faint P _ T,late,
    a.one T K,a.enough T K,a.cutoff P _ T K rfl⟩⟩

end CutOverlaps.Canopy
end

/-! The fractional cover depends only on a function, away from all
incidence data and measures. We pay a dart of label s from the local
account of its forbidden disk b s. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

variable [Fintype κ] {θ : ℝ}

structure Cover (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ)
    (H δ θ ε : ℝ) where
  pay : (ℂ → ℂ) → κ → ℝ
  nonneg : ∀ f i, 0 ≤ pay f i
  budget : ∀ f, Good Ω J H δ f → ∑ i, pay f i ≤ 1+θ
  covers : ∀ f h s, Good Ω J H δ f → Good Ω J H δ h →
    Edge A b g s ε f h → Edge A b g (b s) ε h f → 1 ≤ pay f s + pay h (b s)

omit [Fintype κ] in
theorem Edge.mono (edge : Edge A b g s ε f h) (le : ε ≤ τ) : Edge A b g s τ f h :=
  fun i ne z hz => (edge i ne z hz).trans le

variable [Nonempty κ]

theorem Geometry.cover (q : Geometry Ω J A b g) (inv : Function.Involutive b)
    (w : Schedule q.e q.D H θ ε q.P (Fintype.card κ)) (pt : 0 < θ) :
    Nonempty (Cover Ω J A b g H q.e θ ε) := by
  refine ⟨⟨fun f i => (w.profile f A).weight w.t (b i),
    fun f i => Profile.weight_nn _ _ _,?_,?_⟩⟩
  · intro f hf
    apply (Equiv.sum_comp (Equiv.ofBijective b inv.bijective) (fun i =>
      (w.profile f A).weight w.t i)).le.trans
    exact (q.valid w hf pt.le).sum pt.le
  intro f h s hf hh ef eh
  have back := q.step w hh eh hf
  dsimp only
  rw [inv s] at back ⊢
  exact Profile.covers (q.valid w hf pt.le) (q.valid w hh pt.le) (q.step w hf ef hh) back

theorem Geometry.payments (q : Geometry Ω J A b g) (inv : Function.Involutive b) :
    ∃ C > 0, ∀ H θ : ℝ, 1 ≤ H → 0 < θ →
      Nonempty (Cover Ω J A b g H q.e θ (4 * tolerance C H θ)) := by
  obtain ⟨a⟩ := fixed q.pos q.small q.big
  refine ⟨_,multiplier_pos q.P a.N a.S a.W (Fintype.card κ),?_⟩
  intro H θ hH pt
  obtain ⟨w⟩ := a.schedule q.P (Fintype.card κ) hH pt le_rfl
  exact q.cover inv w pt

end CutOverlaps.Canopy
end

/-! Fractional accounting on a finite deterministic graph. Loops
use both orientations, and parallel edges keep their own tags. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

open DistinctPressure.Nonbacktracking
variable [Fintype κ] {θ : ℝ}

theorem Cover.count {V E : Type*} [Fintype V] (u : Cover Ω J A b g H δ θ ε)
    (G : Graph V E κ) (bar : G.bar = b) (R : V → ℂ → ℂ)
    (good : ∀ v, Good Ω J H δ (R v))
    (edges : ∀ a ∈ G.darts, Edge A b g (G.tag a) ε (R (G.src a)) (R (G.dst a))) :
    (G.darts.card:ℝ)/2 ≤ (1+θ)*Fintype.card V := by
  let port := fun a => (G.src a,G.tag a)
  let price : V × κ → ℝ := fun v => u.pay (R v.1) v.2
  let f := fun a => price (port a)
  have inj : InjOn port (↑G.darts : Set E) := by
    intro a ha d hd eq
    exact G.determined a ha d hd (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have cost : ∑ a ∈ G.darts, f a ≤ (1+θ)*Fintype.card V := by
    calc
      _ = ∑ p ∈ G.darts.image port, price p := (Finset.sum_image inj).symm
      _ ≤ ∑ p, price p := Finset.sum_le_univ_sum_of_nonneg (fun _ => u.nonneg _ _)
      _ = ∑ v, ∑ i, u.pay (R v) i := Fintype.sum_prod_type _
      _ ≤ ∑ _ : V, (1+θ) := Finset.sum_le_sum fun v _ => u.budget _ (good v)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have cost' : (∑ a ∈ G.darts, f (G.rev a)) = ∑ a ∈ G.darts, f a :=
    Finset.sum_bij' (fun a _ => G.rev a) (fun a _ => G.rev a) G.paired G.paired
      (fun a _ => G.reverse a) (fun a _ => G.reverse a) (fun _ _ => rfl)
  have charge (a) (ha : a ∈ G.darts) : (1:ℝ) ≤ f a + f (G.rev a) := by
    have back := edges (G.rev a) (G.paired a ha)
    change 1 ≤ u.pay (R (G.src a)) (G.tag a) + u.pay (R (G.dst a)) (G.tag (G.rev a))
    rw [G.opposite a ha,bar] at back ⊢
    rw [G.dst_rev a] at back
    exact u.covers _ _ _ (good _) (good _) (edges a ha) back
  have h := Finset.sum_le_sum charge
  rw [Finset.sum_add_distrib,cost',Finset.sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,cost]

universe v e'

def GraphBound (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ)
    (H δ θ ε : ℝ) :=
  ∀ {V : Type v} {E : Type e'} [Fintype V] (G : Graph V E κ), G.bar = b →
    ∀ R : V → ℂ → ℂ, (∀ v, Good Ω J H δ (R v)) →
    (∀ a ∈ G.darts, Edge A b g (G.tag a) ε (R (G.src a)) (R (G.dst a))) →
    (G.darts.card:ℝ)/2 ≤ (1+θ)*Fintype.card V

variable [Nonempty κ]

theorem graph_additive (a : Disks Ω J A b g) (inv : Function.Involutive b) :
    ∃ δ > 0, ∃ C > 0, ∀ H θ ε : ℝ, 1 ≤ H → 0 < θ → ε ≤ tolerance C H θ →
      GraphBound.{v,e',_} Ω J A b g H δ θ ε := by
  obtain ⟨q⟩ := a.geometry
  obtain ⟨C,pc,cover⟩ := q.payments inv
  refine ⟨_,q.pos,C,pc,?_⟩
  intro H θ ε hH pt le V E _ G bar R good edges
  obtain ⟨u⟩ := cover H θ hH pt
  apply u.count G bar R good
  exact fun x hx => (edges x hx).mono (le.trans (by linarith only [tolerance_pos C H θ]))

/-- Four-disk graph theorem. The cardinality of the dart set counts
each unoriented edge twice, including loops. -/
theorem graph (a : Disks Ω J A b g) (inv : Function.Involutive b) :
    ∃ δ > 0, ∃ C > 0, ∀ H θ ε : ℝ, 1 ≤ H → 0 < θ → θ ≤ 1 →
      ε ≤ (2:ℝ)^(-C*(H+1)/θ) → GraphBound.{v,e',_} Ω J A b g H δ θ ε := by
  obtain ⟨δ,p,C,pc,h⟩ := graph_additive a inv
  exact ⟨δ,p,C,pc,fun H θ ε hH pt ht he => h H θ ε hH pt (he.trans (target pc hH pt ht))⟩

end CutOverlaps.Canopy
end

/-! On a compact set a countable family of good representatives
suffices. Only point evaluations of the original family have to be
measurable. The nearest representative chosen here is the first one
passing countably many tests, with a default if all tests fail. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

open MeasureTheory TopologicalSpace

variable {V : Type*} [MeasurableSpace V] {K : Set ℂ}

private theorem selector (p : V → ℕ → Prop)
    (hm : ∀ n, MeasurableSet {v | p v n}) :
    ∃ code : V → ℕ, Measurable code ∧ ∀ v, (∃ n, p v n) → p v (code v) := by
  let q : V → ℕ → Prop := fun v n => p v n ∨ ¬∃ m, p v m
  have live (v) : ∃ n, q v n := by
    by_cases h : ∃ n, p v n
    · exact ⟨_,.inl h.choose_spec⟩
    exact ⟨0,.inr h⟩
  have ms (n) : MeasurableSet {v | q v n} := by
    unfold q
    rw [setOf_or]
    have hit : MeasurableSet {v | ∃ m, p v m} := by
      rw [setOf_exists]
      exact MeasurableSet.iUnion hm
    exact (hm n).union hit.compl
  exact ⟨_,measurable_find live ms,fun v h => Or.resolve_right (Nat.find_spec (live v)) (not_not.mpr h)⟩

theorem approximate (c : IsCompact K) (ne : K.Nonempty) (sub : K ⊆ Ω) (pe : 0 < τ)
    (R : V → ℂ → ℂ) (m : ∀ z ∈ K, Measurable (fun v => R v z))
    (has : ∃ v, Good Ω J H δ (R v)) :
    ∃ (code : V → ℕ) (repr : ℕ → ℂ → ℂ), Measurable code ∧
      (∀ n, Good Ω J H δ (repr n)) ∧
      ∀ v, Good Ω J H δ (R v) → ∀ z ∈ K, ‖R v z - repr (code v) z‖ ≤ τ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp c
  letI : Nonempty K := ne.to_subtype
  let X := {v // Good Ω J H δ (R v)}
  let F : X → C(K,ℂ) := fun x =>
    ⟨K.restrict (R x.val), (x.property.diff.continuousOn.mono sub).restrict⟩
  let Y := range F
  letI : Nonempty Y := ⟨⟨_,mem_range_self (f := F) ⟨_,has.choose_spec⟩⟩⟩
  choose u eq using fun n => (denseSeq Y n).property
  let repr := fun n => R (u n).val
  let p := fun v n => ∀ k, ‖R v (denseSeq K k) - repr n (denseSeq K k)‖ ≤ τ
  have ms (n) : MeasurableSet {v | p v n} := by
    unfold p
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_le
      (((m _ (denseSeq K k).property).sub measurable_const).norm) measurable_const
  obtain ⟨code,cm,ok⟩ := selector p ms
  refine ⟨code,repr,cm,fun n => (u n).property,?_⟩
  intro v hv z hz
  let x : X := ⟨v,hv⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq Y).exists_dist_lt ⟨F x,mem_range_self _⟩ pe
  change dist (F x) (denseSeq Y n).val < τ at hn
  rw [← eq n] at hn
  have pass : p v n := by
    intro k
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := F x) (g := F (u n)) (denseSeq K k)).trans hn.le
  exact (denseRange_denseSeq K).induction_on (p := fun y =>
    ‖F x y - F (u (code v)) y‖ ≤ τ) ⟨z,hz⟩
    (isClosed_le (((F x).continuous.sub (F (u (code v))).continuous).norm) continuous_const)
    (ok v ⟨n,pass⟩)

end CutOverlaps.Canopy
end

/-! Transfer to measurable prices. On the union of the source disks
we can replace every good map by a good representative within τ.
This changes the two sides of each edge by at most τ each. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

variable {V : Type*} [MeasurableSpace V] {θ : ℝ}

def disks (A : Layout κ) := ⋃ i, A.disk i 0

theorem mem_disks {x : ℂ} (hx : x ∈ A.disk i 0) : x ∈ disks A :=
  mem_iUnion.mpr ⟨_,hx⟩

theorem Geometry.transfer (q : Geometry Ω J A b g) (pt : 0 < τ) (le : ε ≤ τ)
    {u v : ℂ → ℂ} (hf : Good Ω J H q.e f) (hu : Good Ω J H q.e u)
    (left : ∀ z ∈ disks A, ‖f z - u z‖ ≤ τ)
    (right : ∀ z ∈ disks A, ‖h z - v z‖ ≤ τ)
    (edge : Edge A b g s ε f h) : Edge A b g s (4*τ) u v := by
  intro i ne x hx
  have y := q.raw.image s i ne hx
  have moved := q.bounds s i ne _ (A.thick i hx (hf.small _ (q.raw.inside i hx)))
    _ (A.thick i hx (hu.small _ (q.raw.inside i hx)))
  have err := moved.2.trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ q.pos.le))
  have r := right _ (mem_disks y)
  rw [norm_sub_rev] at r
  calc
    _ ≤ ‖v (g s x)-h (g s x)‖ + ‖h (g s x)-g s (u x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ τ + (ε + τ) := add_le_add r
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (edge i ne x hx) (err.trans (left x (mem_disks hx)))))
    _ ≤ _ := by linarith only [pt,le]

variable [Fintype κ]

structure Observable (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ)
    (H δ θ ε : ℝ) (R : V → ℂ → ℂ) where
  pay : κ → V → ℝ
  measurable : ∀ s, Measurable (pay s)
  nonneg : ∀ s v, 0 ≤ pay s v
  budget : ∀ v, ∑ s, pay s v ≤ 1+θ
  covers : ∀ s v w, Good Ω J H δ (R v) → Good Ω J H δ (R w) →
    Edge A b g s ε (R v) (R w) → Edge A b g (b s) ε (R w) (R v) →
    1 ≤ pay s v + pay (b s) w

theorem Geometry.observable [Nonempty κ] (q : Geometry Ω J A b g)
    (u : Cover Ω J A b g H q.e θ (4*τ)) (pt : 0 < τ) (le : ε ≤ τ)
    (R : V → ℂ → ℂ) (m : ∀ z ∈ disks A, Measurable (fun v => R v z))
    (has : ∃ v, Good Ω J H q.e (R v)) :
    Nonempty (Observable Ω J A b g H q.e θ ε R) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have live : (disks A).Nonempty := ⟨_,mem_disks (q.raw.center i)⟩
  have sub : disks A ⊆ Ω := iUnion_subset q.raw.inside
  have comp : IsCompact (disks A) := isCompact_iUnion fun i => isCompact_closedBall (A.center i) (A.radius i + 0)
  obtain ⟨code,repr,cm,good,near⟩ := approximate comp live sub pt R m has
  refine ⟨⟨fun i v => u.pay (repr (code v)) i,?_,fun _ _ => u.nonneg _ _,
    fun v => u.budget _ (good (code v)),?_⟩⟩
  · intro j
    exact (measurable_of_countable (fun n => u.pay (repr n) j)).comp cm
  intro j v w hv hw edge back
  exact u.covers _ _ _ (good (code v)) (good (code w))
    (q.transfer pt le hv (good _) (near v hv) (near w hw) edge)
    (q.transfer pt le hw (good _) (near w hw) (near v hv) back)

end CutOverlaps.Canopy
end

/-! An admissible pair measure has subprobability marginals. Paying
each edge by the prices at its two endpoints therefore costs no more
than the budget of the original probability space. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

open MeasureTheory
variable {V : Type*} [MeasurableSpace V] {θ : ℝ}
    {ν : Measure V} {γ η : Measure (V × V)} {R : V → ℂ → ℂ}

structure Admits (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ) (ε : ℝ) (s : κ)
    (ν : Measure V) (R : V → ℂ → ℂ) (γ : Measure (V × V)) : Prop where
  left : γ.fst ≤ ν
  right : γ.snd ≤ ν
  edges : ∀ᵐ z ∂γ, Edge A b g s ε (R z.1) (R z.2) ∧ Edge A b g (b s) ε (R z.2) (R z.1)

namespace Observable

variable [Fintype κ] [IsProbabilityMeasure ν] (u : Observable Ω J A b g H δ θ ε R)

theorem integrable (s : κ) : Integrable (u.pay s) ν := by
  apply (integrable_const (1+θ)).mono' (u.measurable s).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (u.nonneg _ _)]
  exact (Finset.single_le_sum (f := fun i => u.pay i v)
    (fun i _ => u.nonneg i v) (Finset.mem_univ s)).trans (u.budget v)

theorem single (good : ∀ᵐ v ∂ν, Good Ω J H δ (R v))
    (a : Admits A b g ε s ν R γ) :
    γ.real univ ≤ (∫ v, u.pay s v ∂ν) + ∫ v, u.pay (b s) v ∂ν := by
  haveI : IsFiniteMeasure γ := by
    apply (isFiniteMeasure_iff γ).mpr
    rw [← Measure.fst_univ]
    exact (a.left _).trans_lt (measure_lt_top _ _)
  have gl : ∀ᵐ z ∂γ, Good Ω J H δ (R z.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (good.filter_mono (ae_mono a.left))
  have gr : ∀ᵐ z ∂γ, Good Ω J H δ (R z.2) :=
    ae_of_ae_map measurable_snd.aemeasurable (good.filter_mono (ae_mono a.right))
  have il : Integrable (fun z => u.pay s z.1) γ :=
    ((u.integrable s).mono_measure a.left).comp_measurable measurable_fst
  have ir : Integrable (fun z => u.pay (b s) z.2) γ :=
    ((u.integrable (b s)).mono_measure a.right).comp_measurable measurable_snd
  have pl := integral_mono_measure a.left (ae_of_all ν (u.nonneg s)) (u.integrable s)
  have pr := integral_mono_measure a.right (ae_of_all ν (u.nonneg (b s))) (u.integrable (b s))
  calc
    _ = ∫ _ : V × V, (1:ℝ) ∂γ := by simp [integral_const]
    _ ≤ ∫ z, u.pay s z.1 + u.pay (b s) z.2 ∂γ := by
      apply integral_mono_ae (integrable_const _) (il.add ir)
      filter_upwards [gl,gr,a.edges] with z hv hw he
      exact u.covers _ _ _ hv hw he.1 he.2
    _ = (∫ x, u.pay s x ∂γ.fst) + ∫ y, u.pay (b s) y ∂γ.snd := by
      rw [integral_add il ir,Measure.fst,Measure.snd,
        integral_map measurable_fst.aemeasurable (u.measurable _).aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable (u.measurable _).aestronglyMeasurable]
    _ ≤ _ := add_le_add pl pr

theorem integrated (ν : Measure V) [IsProbabilityMeasure ν] :
    ∑ s, (∫ v, u.pay s v ∂ν) ≤ 1+θ := by
  have ok (i) (_ : i ∈ Finset.univ) : Integrable (u.pay i) ν := u.integrable i
  rw [←integral_finset_sum _ ok]
  calc
    _ ≤ ∫ _ : V, (1+θ) ∂ν :=
      integral_mono (integrable_finset_sum _ ok) (integrable_const _) u.budget
    _ = _ := by rw [integral_const,probReal_univ,one_smul]

include u in
theorem pair {t : κ} (inv : Function.Involutive b) (free : ∀ i, b i ≠ i)
    (diff : s ≠ t) (cross : s ≠ b t) (good : ∀ᵐ v ∂ν, Good Ω J H δ (R v))
    (a : Admits A b g ε s ν R γ) (a' : Admits A b g ε t ν R η) :
    γ.real univ + η.real univ ≤ 1+θ := by
  have distinct : b s ≠ t := fun h => cross ((inv s).symm.trans (congrArg b h))
  have apart : Disjoint ({s,b s} : Finset κ) {t,b t} := by
    simp
    exact ⟨⟨diff.symm,distinct.symm⟩,cross.symm,inv.injective.ne diff.symm⟩
  let cost i := ∫ v, u.pay i v ∂ν
  apply le_trans (add_le_add (u.single good a) (u.single good a'))
  calc
    _ = ∑ i ∈ ({s,b s} ∪ {t,b t} : Finset κ), cost i := by
      rw [Finset.sum_union apart,Finset.sum_pair (free s).symm,Finset.sum_pair (free t).symm]
    _ ≤ ∑ i, cost i := Finset.sum_le_univ_sum_of_nonneg
      (fun i => integral_nonneg (u.nonneg i))
    _ ≤ _ := u.integrated ν

end Observable

end CutOverlaps.Canopy
end

/-! Couplings for a pair of distinct generators. Only measurability
of individual evaluations on the source disks is needed. Neither
optimal transport nor rational approximations to the marginals enter
the proof. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

open MeasureTheory
universe v
variable {θ : ℝ}

def PairBound (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ)
    (H δ θ ε : ℝ) :=
  ∀ {V : Type v} [MeasurableSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
    (R : V → ℂ → ℂ), (∀ z ∈ disks A, Measurable (fun v => R v z)) →
    (∀ᵐ v ∂ν, Good Ω J H δ (R v)) →
    ∀ s t, s ≠ t → s ≠ b t → ∀ γ η : Measure (V × V),
    Admits A b g ε s ν R γ → Admits A b g ε t ν R η →
    γ.real univ + η.real univ ≤ 1+θ

variable [Fintype κ] [Nonempty κ]

theorem copies_additive (a : Disks Ω J A b g) (inv : Function.Involutive b)
    (free : ∀ i, b i ≠ i) :
    ∃ δ > 0, ∃ C > 0, ∀ H θ ε : ℝ, 1 ≤ H → 0 < θ → ε ≤ tolerance C H θ →
      PairBound.{v,_} Ω J A b g H δ θ ε := by
  obtain ⟨q⟩ := a.geometry
  obtain ⟨C,pc,cover⟩ := q.payments inv
  refine ⟨_,q.pos,C,pc,?_⟩
  intro H θ ε hH pt he V _ ν _ R hm good s t diff cross γ η c d
  obtain ⟨u⟩ := cover H θ hH pt
  obtain ⟨w⟩ := q.observable u (tolerance_pos C H θ) he R hm good.exists
  exact w.pair inv free diff cross good c d

/-- The original precision bound for two subcouplings. -/
theorem copies (a : Disks Ω J A b g) (inv : Function.Involutive b)
    (free : ∀ i, b i ≠ i) :
    ∃ δ > 0, ∃ C > 0, ∀ H θ ε : ℝ, 1 ≤ H → 0 < θ → θ ≤ 1 →
      ε ≤ (2:ℝ)^(-C*(H+1)/θ) → PairBound.{v,_} Ω J A b g H δ θ ε := by
  obtain ⟨δ,p,C,pc,h⟩ := copies_additive a inv free
  exact ⟨δ,p,C,pc,fun H θ ε hH pt ht he => h H θ ε hH pt (he.trans (target pc hH pt ht))⟩

end CutOverlaps.Canopy
end
