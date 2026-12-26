import CutOverlaps.CoastBranches
import CutOverlaps.PacketGainTraceSpell
import CutOverlaps.PlaceSelectShieldCover

/-! Charges and recovery domains for either multiplier case, independent of any pressure contradiction. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
open CutOverlaps.Tandem (Setup Fractions)
namespace CutOverlaps.History.Sets.Shield.AxisTools

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable [Fintype A] {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {q : ℂ} (p : Setup F K D I V i q)

include p

theorem recover (sub : I ⊆ U) (dom : DomainSystem U W φ)
    (near : Neighborhood U Δ φ) (inside : Δ ⊆ Ω) (fail : ¬ ExponentialLower φ I) :
    Charges U I φ := by
  rcases p.alternatives with one | nr
  · have all := traces p one fail near.outer inside
    have chart : ConformalMap Δ id :=
      ⟨near.outer,analyticOnNhd_id,by intro z hz; simp,injOn_id _⟩
    have same (j) : EqOn (reindex Δ id φ j) (φ j) Δ := by
      intro z hz
      change φ j (Function.invFunOn id Δ (id z)) = _
      rw [(injOn_id Δ).leftInvOn_invFunOn hz]
    have origin : (0:ℂ) ∈ id '' U := ⟨0,sub (interior_subset p.room),rfl⟩
    have h := change_traces same (fun j => (near.letters j).maps) all
    apply polynomial_charges i near dom.connected chart origin _ p.compact sub
    rwa [image_id]
  exact nonreal F nr p.nonlinear p.compact p.conn.nonempty sub
    (fun j => (p.sys.forward j).mono_left p.sys.sub) dom (near.sub.trans inside) fail

theorem setup_context [Nonempty A] (fail : ¬ ExponentialLower φ I) :
    Nonempty (Context φ I) := by
  obtain ⟨O,W,Δ,U,sub,_,dom,near,embed,hU,_,inside,wv,_,sys⟩ :=
    complex_pad p.sys p.compact p.conn.nonempty p.conn.isPreconnected F.op p.base
  have inΔ := sub.trans near.sub
  have hull := closure_minimal embed hU.isClosed
  have q' : RegularSystem φ (closure Δ) V :=
    ⟨p.sys.compact,hull.trans sys.inside,
      fun j => (p.sys.forward j).mono_right (inΔ.trans subset_closure),
      p.sys.strict,p.sys.injective,p.sys.regular⟩
  have charges := recover p sub dom near
    (embed.trans (inside.trans (wv.trans p.inside))) fail
  exact ⟨O,Δ,closure Δ,V,p.room,sub,fun j => (p.sys.forward j).mono_left p.sys.sub,
    near,dom.connected,subset_closure,hU.of_isClosed_subset isClosed_closure hull,
    near.connected.closure,q',charges⟩

end CutOverlaps.History.Sets.Shield.AxisTools
end

/-! Quantitative continuation from the attractor, including attractors in a proper analytic arc. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable {T K : Set ℂ} {a b r : ℝ} {f g : ℂ → ℂ}
open AnalyticOverlaps.Field
open Components Phase RealMultipliers
variable {F : OpenFamily Ω φ} {D : ℝ} {V : Set ℂ} {i : A} {q : ℂ}

open Zeros

theorem propagate (p : Setup F K D I V i q) (b : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ f : ℂ → ℂ, Bounded V f ((2:ℝ)^b) →
      (∀ t ∈ K, ‖f t‖ ≤ period (C*n)) → ∀ z ∈ I, ‖f z‖ ≤ period n := by
  obtain ⟨r,a,Y,data⟩ := layout p.compact p.conn.isPreconnected p.conn.nonempty p.sys.inside
  obtain ⟨T,sub,near,v,tree⟩ := local_fork p data.radius
  have center : (0:ℂ) ∈ I := interior_subset p.room
  obtain ⟨L,price⟩ := Segment.to_dyadic (Segment.cost (v^2))
  let C := (2*L+5)*a*(b+1)
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro n positive f bound small z hz
  by_contra! large
  have rank := Segment.initial_rank b positive large
  have pos := Nat.mul_pos (Nat.succ_pos b) positive
  have seed : Peak f ((2:ℝ)^b) r z ((b+1)*n) :=
    ⟨z,mem_closedBall_self data.radius.le,rank⟩
  have peak := (data.transfer _ hz _ center).forward _ _ bound _ pos seed
  obtain ⟨t,ht,high⟩ := tree.peak data.radius data.small (data.room _ center) bound
    (Nat.mul_pos data.cost pos) peak near price
  have one : 1 ≤ (2:ℝ)^(C*n) * ‖f t‖ := by
    unfold C
    rw [mul_assoc,mul_assoc]
    exact (one_le_pow₀ (by norm_num)).trans high
  exact Segment.excessive positive one (small t (sub ht))

end CutOverlaps.Tandem
end

/-! A finite script has one fresh letter per row. A row can ignore
that letter, which represents a prescribed pair. On selected rows
both sides use the same given spelling. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}

open Components Phase

structure Script (A : Type*) (U : Type) (n : ℕ) where
  left : Fin n → U → List A
  right : Fin n → U → List A
  width : ℕ → ℕ
  length : ∀ (j : Fin n) (u : U), (left j u).length = width j.val

def Script.remaining (b : Script A U n) (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico j n, b.width k

def Script.selected (b : Script A U n) (letter : U → List A) (j : Fin n) :=
  ∀ u, b.left j u = letter u ∧ b.right j u = letter u

structure PathLaw (φ : A → ℂ → ℂ) (Δ : Set ℂ)
    (b : Script A U n) (x : Fin n → U) (R : ℕ → ℂ → ℂ) (δ : ℝ) : Prop where
  initial : ∀ z ∈ Δ, R 0 z = z
  small : ∀ l ≤ n, ∀ z ∈ Δ, ‖R l z - z‖ ≤ δ
  smooth : ∀ l ≤ n, DifferentiableOn ℂ (R l) Δ
  step : ∀ j : Fin n, ∀ z ∈ Δ,
    R j.val (RealMultipliers.word φ (b.left j (x j)) z) =
      RealMultipliers.word φ (b.right j (x j)) (R (j.val+1) z)

def Accurate (I : Set ℂ) (b : Script A U n) (S : Finset (Fin n))
    (E : Fin n → ℝ) (R : ℕ → ℂ → ℂ) (c : ℝ) :=
  ∀ j ∈ S, (∃ z ∈ I, (2:ℝ)^(-E j) ≤ ‖R (j.val+1) z-z‖) ∧
    ∀ z ∈ I, ‖R n z-z‖ ≤ (2:ℝ)^(-c*((b.remaining (j.val+1):ℝ)+1)*(E j+1))

def Cost (C D M : ℕ) : ℝ := 2*C*((D:ℝ)+1)*M+1

def bits (E : ℝ) := ⌈E⌉₊ + 1

structure Lens (φ : A → ℂ → ℂ) (I Ω Δ : Set ℂ) (σ : ℝ) where
  C : ℕ
  D : ℕ
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ σ
  unit : δ ≤ 1
  zone : Ω ⊆ Δ
  visible : I ⊆ Ω
  open_set : IsOpen Δ
  safe : ∀ z ∈ Ω, ∀ y : ℂ, ‖y-z‖ ≤ δ → y ∈ Δ
  stable : ∀ a, MapsTo (φ a) I I
  inner : ∀ a, MapsTo (φ a) Ω Ω
  unique : ∀ a, InjOn (φ a) Δ
  invariant : ∀ a, MapsTo (φ a) Δ Δ
  weak : ∀ a, ∀ x ∈ Δ, ∀ y ∈ Δ, ‖φ a x-φ a y‖ ≤ ‖x-y‖
  recover : ∀ (w : List A) d k, w.length ≤ d → 0 < k → ∀ F : ℂ → ℂ,
    Zeros.Bounded Δ F ((2:ℝ)^1) →
    (∀ x ∈ I, ‖F (RealMultipliers.word φ w x)‖ ≤ period (C*(D*d+1)*k)) →
    ∀ z ∈ Ω, ‖F z‖ ≤ period k

end CutOverlaps.Tandem
end

/-! The super-exponential coincidence assumption on K suffices on the entire observation neighborhood. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable {T K : Set ℂ} {a b r : ℝ} {f g : ℂ → ℂ}
open AnalyticOverlaps.Field
open Components Phase RealMultipliers
variable [Fintype A] {F : OpenFamily Ω φ} {D : ℝ} {V : Set ℂ} {i : A} {q : ℂ}

open History

omit [Fintype A] in
theorem word_difference (p : Setup F K D I V i q) (u v : List A)
    (le : Metric.diam Ω ≤ (2:ℝ)^m) :
    Zeros.Bounded V (fun z => AnalyticOverlaps.Field.word φ v z -
      AnalyticOverlaps.Field.word φ u z) ((2:ℝ)^m) := by
  have hv := Regular.words (open_regular F) v
  have hu := Regular.words (open_regular F) u
  refine ⟨by positivity,(hv.analytic.differentiableOn.sub
    hu.analytic.differentiableOn).mono p.inside,?_⟩
  intro z hz
  rw [← dist_eq_norm]
  exact (dist_le_diam_of_mem p.bounded (hv.maps (p.inside hz)) (hu.maps (p.inside hz))).trans le

theorem crowded_of_fast (p : Setup F K D I V i q)
    {u v : ℕ → List A} {e : ℕ → ℝ} (h : FastOn φ u v K c e) :
    ¬ ExponentialLower φ I := by
  rintro ⟨w,pw,lower⟩
  obtain ⟨b,le⟩ := Segment.to_dyadic (Metric.diam Ω)
  obtain ⟨C,_,transfer⟩ := propagate p b
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨k,pk,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually (gt_mem_nhds pw))).exists
  obtain ⟨j,distinct,pos,bound,close⟩ := (h.distinct.and
    ((h.grows.eventually (eventually_gt_atTop (0:ℕ))).and
      (h.bound.and (h.geometric (show 0 < (1/2:ℝ)^(C*k) by positivity))))).exists
  let m := (u j).length
  have smallK : ∀ z ∈ K, ‖AnalyticOverlaps.Field.word φ (v j) z -
      AnalyticOverlaps.Field.word φ (u j) z‖ ≤ period (C*(k*m)) := by
    intro z hz
    rw [period,tolerance_nat,← mul_assoc,pow_mul]
    exact (bound z hz).trans close
  have upper := transfer (k*m) (Nat.mul_pos pk pos) _ (word_difference p _ _ le) smallK
  have hi : wordGap φ I (u j) (v j) ≤ period (k*m) := by
    refine csSup_le (p.conn.nonempty.image _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact upper _ hz
  have lo := lower _ _ (h.length j)
    (fun eq => distinct (eq.mono (p.sub.trans interior_subset)))
  rw [period,tolerance_nat,pow_mul] at hi
  exact (pow_lt_pow_left₀ small (by positivity) (show m ≠ 0 from pos.ne')).not_ge (lo.trans hi)

theorem crowded (p : Setup F K D I V i q) (fail : ¬ ExponentialLower φ K) :
    ¬ ExponentialLower φ I := by
  obtain ⟨u,v,h⟩ := fast_of_no_lower p.core.compact.isBounded p.core.forward fail
  exact crowded_of_fast p h

end CutOverlaps.Tandem
end

/-! The state before a selected step is determined by its strict
past. The states following that step, for histories with a common
strict future, differ little on a common suffix image. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open Components Phase RealMultipliers
variable {b : Script A U n} {x y : Fin n → U} {P Q : ℕ → ℂ → ℂ}
    {S : Finset (Fin n)} {E : Fin n → ℝ}
namespace Lens

variable (r : Lens φ I Ω Δ σ)
include r

omit r in
theorem maps {T : Set ℂ} (s : ∀ i, MapsTo (φ i) T T)
    (w : List A) : MapsTo (RealMultipliers.word φ w) T T := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (s i).comp ih

theorem injective (w : List A) : InjOn (RealMultipliers.word φ w) Δ := by
  induction w with
  | nil => exact injOn_id _
  | cons i w ih => exact (r.unique i).comp ih (maps r.invariant w)

theorem weak_word (w : List A) {z u : ℂ} (hz : z ∈ Δ) (hu : u ∈ Δ) :
    ‖RealMultipliers.word φ w z-RealMultipliers.word φ w u‖ ≤ ‖z-u‖ := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact (r.weak i _ (maps r.invariant w hz) _ (maps r.invariant w hu)).trans ih

theorem on_domain (p : PathLaw φ Δ b x P r.δ) (h : k ≤ n) : MapsTo (P k) Ω Δ :=
  fun z hz => r.safe z hz _ (p.small k h z (r.zone hz))

theorem past (p : PathLaw φ Δ b x P r.δ) (q : PathLaw φ Δ b y Q r.δ)
    (limit : k ≤ n) (same : ∀ j : Fin n, j.val < k → x j = y j) :
    ∀ z ∈ Ω, P k z = Q k z := by
  induction k with
  | zero =>
    intro z hz
    exact (p.initial z (r.zone hz)).trans (q.initial z (r.zone hz)).symm
  | succ k ih =>
    let j : Fin n := ⟨k,limit⟩
    have eq := same j (Nat.lt_succ_self k)
    have before := ih (Nat.le_of_lt limit) (fun i hi => same i (Nat.lt_succ_of_lt hi))
    intro z hz
    apply r.injective (b.right j (x j)) (r.on_domain p limit hz) (r.on_domain q limit hz)
    have left := p.step j z (r.zone hz)
    have right := q.step j z (r.zone hz)
    rw [←eq] at right
    exact left.symm.trans ((before _ (maps r.inner (b.left j (x j)) hz)).trans right)

theorem after (p : PathLaw φ Δ b x P r.δ) (q : PathLaw φ Δ b y Q r.δ)
    (limit : k ≤ n) (same : ∀ j : Fin n, k ≤ j.val → x j = y j)
    (close : ∀ z ∈ I, ‖P n z-Q n z‖ ≤ ε) :
    ∃ w : List A, w.length ≤ b.remaining k ∧
      ∀ z ∈ I, ‖P k (RealMultipliers.word φ w z) - Q k (RealMultipliers.word φ w z)‖ ≤ ε := by
  induction limit using Nat.decreasingInduction with
  | self => exact ⟨[],Nat.zero_le _,close⟩
  | of_succ k hk ih =>
    obtain ⟨w,len,h⟩ := ih (fun i hi => same i (Nat.le_of_lt hi))
    let j : Fin n := ⟨k,hk⟩
    have eq := same j le_rfl
    refine ⟨b.left j (x j) ++ w,?_,?_⟩
    · rw [List.length_append,b.length,Script.remaining,Finset.sum_eq_sum_Ico_succ_bot hk]
      exact Nat.add_le_add_left len _
    intro z hz
    rw [RealMultipliers.word_append,Function.comp_apply]
    have hi := maps r.stable w hz
    have hd := r.zone (r.visible hi)
    have right := q.step j _ hd
    rw [←eq] at right
    have le := r.weak_word (b.right j (x j))
      (r.on_domain p hk (r.visible hi)) (r.on_domain q hk (r.visible hi))
    rw [← p.step j _ hd,←right] at le
    exact le.trans (h z hz)

end Lens

end CutOverlaps.Tandem
end

/-! Pay for propagation only on the portion of the script following
the selected step. Each index may have its own real threshold. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}

open Components Phase

theorem bits_pos (t : ℝ) : 0 < bits t := Nat.succ_pos _

theorem bits_sound (t : ℝ) : (1/2:ℝ)^(bits t) < 2^(-t) := by
  have lt : t < bits t := by
    unfold bits
    push_cast
    exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
  rw [←tolerance_nat,tolerance]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg lt)

theorem cost_pos (C D M : ℕ) : 0 < Cost C D M := by unfold Cost; positivity

theorem expense (C D M d : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    (↑(C*(D*d+1)*(M*bits t)+1):ℝ) ≤ Cost C D M*((d:ℝ)+1)*(t+1) := by
  have h : (bits t:ℝ) ≤ 2*(t+1) := by
    unfold bits
    push_cast
    linarith only [ht,Nat.ceil_lt_add_one (zero_le_one.trans ht)]
  have p : 1 ≤ ((d:ℝ)+1)*(t+1) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by linarith)
  push_cast
  calc
    _ ≤ (C:ℝ)*(((D:ℝ)+1)*(d+1))*(M*(2*(t+1))) + ((d:ℝ)+1)*(t+1) := by
      have le : (D:ℝ)*d+1 ≤ ((D:ℝ)+1)*(d+1) := by
        linarith only [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) d]
      gcongr
    _ = _ := by unfold Cost; ring

theorem terminal (C D M d : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    (2:ℝ)^(-Cost C D M*((d:ℝ)+1)*(t+1)) ≤ period (C*(D*d+1)*(M*bits t)+1) := by
  rw [period,tolerance]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [neg_mul,neg_mul]
  exact neg_le_neg (expense C D M d t ht)

end CutOverlaps.Tandem
end

/-! A shared future determines the state on the full observation
domain at the required precision. The final closeness is tested only
on the invariant set, including for the empty suffix. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open Components Phase RealMultipliers
variable {b : Script A U n} {x y : Fin n → U} {P Q : ℕ → ℂ → ℂ}
    {S : Finset (Fin n)} {E : Fin n → ℝ}
namespace Lens

variable (r : Lens φ I Ω Δ σ)
include r

theorem difference (p : PathLaw φ Δ b x P r.δ) (q : PathLaw φ Δ b y Q r.δ)
    (limit : k ≤ n) : Zeros.Bounded Δ (fun z => P k z-Q k z) ((2:ℝ)^1) := by
  refine ⟨by norm_num,(p.smooth k limit).sub (q.smooth k limit),?_⟩
  intro z hz
  have le := norm_sub_le_norm_sub_add_norm_sub (P k z) z (Q k z)
  rw [norm_sub_rev z (Q k z)] at le
  rw [pow_one]
  linarith only [le,p.small k limit z hz,q.small k limit z hz,r.unit]

theorem identify (p : PathLaw φ Δ b x P r.δ) (q : PathLaw φ Δ b y Q r.δ)
    (j : Fin n) (same : ∀ i > j, x i = y i) (mem : j ∈ S)
    (pos : 0 < M) (big : 1 ≤ E j)
    (kp : Accurate I b S E P (Cost r.C r.D M))
    (kq : Accurate I b S E Q (Cost r.C r.D M)) :
    ∀ z ∈ Ω, ‖P (j.val+1) z-Q (j.val+1) z‖ ≤ (1/2:ℝ)^(M*bits (E j)) := by
  let D := b.remaining (j.val+1)
  let W := r.C*(r.D*D+1)*(M*bits (E j))
  have close (z) (hz : z ∈ I) : ‖P n z-Q n z‖ ≤ period W := by
    have le := norm_sub_le_norm_sub_add_norm_sub (P n z) z (Q n z)
    rw [norm_sub_rev z (Q n z)] at le
    have price := terminal r.C r.D M D _ big
    have u := ((kp j mem).2 z hz).trans price
    have v := ((kq j mem).2 z hz).trans price
    exact le.trans ((add_le_add u v).trans_eq ((two_mul _).symm.trans (Ball.period_double W)))
  obtain ⟨w,hw,hit⟩ := r.after p q j.isLt (fun i hi => same i hi) close
  have endpt := r.recover w D _ hw (Nat.mul_pos pos (bits_pos (E j))) _
    (r.difference p q j.isLt) hit
  simpa only [period,tolerance_nat] using endpt

end Lens

end CutOverlaps.Tandem
end

/-! Build the exact local tests required by the uniform finite charge
theorem. The states on each successful script can be chosen separately. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open Components Phase RealMultipliers
variable {b : Script A U n} {x y : Fin n → U} {P Q : ℕ → ℂ → ℂ}
    {S : Finset (Fin n)} {E : Fin n → ℝ}

def Success (φ : A → ℂ → ℂ) (I Δ : Set ℂ) (b : Script A U n)
    (S : Finset (Fin n)) (E : Fin n → ℝ) (δ C : ℝ) (x : Fin n → U) :=
  ∃ R, PathLaw φ Δ b x R δ ∧ Accurate I b S E R C

namespace Lens

variable (r : Lens φ I Ω Δ σ)
include r

theorem mark (pos : 0 < M) {j : Fin n} (mem : j ∈ S) (big : 1 ≤ E j)
    {letter : U → List A} (sel : b.selected letter j)
    {Z : (Fin n → U) → Prop}
    (ok : ∀ x, Z x → Success φ I Δ b S E r.δ (Cost r.C r.D M) x) :
    Mark Ω I (fun u => RealMultipliers.word φ (letter u)) σ M Z j := by
  have choose (x) : ∃ R, Z x →
      PathLaw φ Δ b x R r.δ ∧ Accurate I b S E R (Cost r.C r.D M) := by
    by_cases h : Z x
    · exact ⟨_,fun _ => (ok x h).choose_spec⟩
    exact ⟨fun _ => id,fun hx => (h hx).elim⟩
  choose R witness using choose
  refine ⟨fun x => R x j.val,fun x => R x (j.val+1),bits (E j),bits_pos _,?_,?_,?_,?_,?_,?_⟩
  · intro x hx z hz
    exact ((witness x hx).1.small _ j.isLt.le z (r.zone hz)).trans r.small
  · intro x hx z hz
    exact ((witness x hx).1.small _ j.isLt z (r.zone hz)).trans r.small
  · intro x hx y hy prev
    exact r.past (witness y hy).1 (witness x hx).1 j.isLt.le
      (fun i hi => prev i hi)
  · intro x hx y hy next
    exact r.identify (witness y hy).1 (witness x hx).1 j next mem pos big
      (witness y hy).2 (witness x hx).2
  · intro x hx z hz
    have eq := (witness x hx).1.step j z (r.zone hz)
    rw [(sel _).1,(sel _).2] at eq
    exact eq
  intro x hx
  obtain ⟨z,hz,moved⟩ := ((witness x hx).2 j mem).1
  exact ⟨(((witness x hx).1.smooth _ j.isLt).analyticOnNhd r.open_set).mono r.zone,
    z,hz,(bits_sound _).trans_le moved⟩

end Lens

end CutOverlaps.Tandem
end

/-! Two histories with arbitrary positive slot law and thresholds
depending on the selected index. The cost of the terminal precision
depends on the suffix length alone. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}

open MobiusOverlaps.Cuts

variable [Fintype U] [Nonempty U] {q : U → ℝ} {letter : U → List A}

def Bound (φ : A → ℂ → ℂ) (I Δ : Set ℂ) (letter : U → List A) (q : U → ℝ) :=
  ∃ C > 0, ∃ c : ℝ, 0 < c ∧ ∃ δ > 0, ∀ n (b : Script A U n) (S : Finset (Fin n))
    (E : Fin n → ℝ), (∀ j ∈ S, b.selected letter j) → (∀ j ∈ S, 1 ≤ E j) →
    ∀ Z : (Fin n → U) → Prop, (∀ x, Z x → Success φ I Δ b S E δ C x) →
      probability (law q) Z ≤ (2:ℝ)^(-(c*S.card))

theorem Lens.bound [DecidableEq U] (r : Lens φ I Ω Δ σ) (h : Full q)
    (fee : Charge Ω I (fun u => RealMultipliers.word φ (letter u)) σ M c)
    (pm : 0 < M) (pc : 0 < c) : Bound φ I Δ letter q := by
  obtain ⟨a⟩ := h.mix
  refine ⟨_,cost_pos r.C r.D M,_,a.rate_pos pc,_,r.pos,?_⟩
  intro n b S E sel big Z ok
  exact independent_markers fee a S (fun j hj => r.mark pm hj (big j hj) (sel j hj) ok)

def Every (φ : A → ℂ → ℂ) (I Δ : Set ℂ) (m : ℕ) :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (sp : Word A m ≃ U) (q : U → ℝ), Full q →
    Bound φ I Δ (fun u => List.ofFn (sp.symm u)) q

theorem every (i : A) (source : Charges Ω I φ)
    (lens : ∀ σ > 0, Nonempty (Lens φ I Ω Δ σ)) :
    ∀ᶠ m : ℕ in atTop, Every φ I Δ m := by
  filter_upwards [source] with m stage
  intro U _ _ sp q h
  obtain ⟨σ,pσ,M,pm,c,pc,fee⟩ := stage U (History.codec i sp)
  obtain ⟨r⟩ := lens σ pσ
  have eq : (History.codec i sp).map φ =
      fun u => RealMultipliers.word φ (List.ofFn (sp.symm u)) := by
    ext u z
    simp only [Coding.map,History.codec,RealMultipliers.OpenFamily.field_word,List.reverse_reverse]
  rw [eq] at fee
  exact r.bound h fee pm pc

end CutOverlaps.Tandem
end

/-! The same lens is available in the two models. The observation
region is the inner complex domain, and the states are holomorphic
on the larger domain. A suffix transports a small round disk in one
case and an interval in the other. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open CutOverlaps.Components CutOverlaps.Phase CutOverlaps.History
open CutOverlaps.History.Sets.Shield
open MobiusOverlaps.Cuts
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval

variable [Fintype A] [Nonempty A]

omit [Fintype A] [Nonempty A] in
private theorem make_lens {U V : Set ℂ} (dom : Neighborhood Ω Δ φ)
    (sys : RegularSystem φ U V) (embed : Δ ⊆ U)
    (visible : I ⊆ Ω) (stable : ∀ i, MapsTo (φ i) I I)
    (J C D : ℕ) (small : period J ≤ σ)
    (safe : ∀ z ∈ Ω, ∀ y : ℂ, ‖y-z‖ ≤ period J → y ∈ Δ)
    (recover : ∀ (w : List A) d k, w.length ≤ d → 0 < k → ∀ F : ℂ → ℂ,
      Zeros.Bounded Δ F ((2:ℝ)^1) →
      (∀ x ∈ I, ‖F (RealMultipliers.word φ w x)‖ ≤ period (C*(D*d+1)*k)) →
      ∀ z ∈ Ω, ‖F z‖ ≤ period k) :
    Nonempty (Lens φ I Ω Δ σ) := by
  refine ⟨⟨C,D,period J,period_pos _,small,History.Jet.unit J,dom.sub,visible,dom.outer,
    safe,stable,dom.maps,dom.injective,fun a => (dom.letters a).maps,?_,recover⟩⟩
  intro a x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm]
  exact sys.weak a (sys.sub (embed hx)) (sys.sub (embed hy))

theorem disk_lens (r : Context φ I) (p : 0 < σ) :
    Nonempty (Lens φ I r.Ω r.Δ σ) := by
  obtain ⟨t⟩ := r.fees p
  refine make_lens r.domain r.system r.embed r.eye r.stable t.J t.C t.D t.small t.safe ?_
  intro w d k len pos F bound small z hz
  apply t.narrow (t.D*d) k pos _ (subset_closure (r.eye (r.keep w r.zero)))
    F bound _ z (subset_closure hz)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := t.cover w len hy
  exact small x hx

theorem interval_lens {G : Generators A} (r : Atlas G) (p : 0 < σ) :
    Nonempty (Lens r.φ (Lift.line unitInterval) r.Ω r.Δ σ) := by
  obtain ⟨t⟩ := r.fees p
  refine make_lens r.domain r.system r.embed r.eye (r.trace.forward G.mapsTo)
    t.J t.C t.D t.small t.safe ?_
  intro w d k len pos F bound small z hz
  obtain ⟨a,eq⟩ := r.supports (extend w.get) w.length
  obtain ⟨u,hu,hit⟩ := t.segment ⟨w.length,a⟩ len
  apply t.narrow (t.D*d) k pos u (subset_closure hu) F bound _ z (subset_closure hz)
  intro y hy
  obtain ⟨x,rfl⟩ := hit y hy
  have h := small x ⟨_,x.property,rfl⟩
  rw [← path_word,eq] at h
  exact h

theorem disk (r : Context φ I) :
    ∀ᶠ m : ℕ in atTop, Every φ I r.Δ m :=
  every (Classical.arbitrary A) r.charges (fun _ p => disk_lens r p)

theorem interval {G : Generators A} (r : Atlas G) :
    ∀ᶠ m : ℕ in atTop, Every r.φ (Lift.line unitInterval) r.Δ m :=
  every (Classical.arbitrary A) r.charges (fun _ p => interval_lens r p)

end CutOverlaps.Tandem
end

/-! On the line and in the plane, divergence of the logarithmic rate already forces eventual distinctness of the maps on the set of observation. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open CutOverlaps.Components CutOverlaps.Phase CutOverlaps.History
open CutOverlaps.History.Sets.Shield
open MobiusOverlaps.Cuts
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval

open AnalyticOverlaps.Field

theorem fast_log (live : I.Nonempty) (bounded : Bornology.IsBounded I)
    (stable : ∀ j, MapsTo (φ j) I I) {u v : ℕ → List A}
    (len : ∀ j, (u j).length = (v j).length)
    (rate : Tendsto (fun j => -Real.log (wordGap φ I (u j) (v j)) / (u j).length)
      atTop atTop) :
    FastOn φ u v I 1 (fun j => wordGap φ I (u j) (v j)) := by
  refine fast_of_gap bounded stable len ?_ rate
  filter_upwards [rate.eventually (eventually_gt_atTop 0)] with j hj eq
  have zero : wordGap φ I (u j) (v j) = 0 := by
    unfold wordGap
    suffices (fun z => ‖AnalyticOverlaps.Field.word φ (v j) z -
      AnalyticOverlaps.Field.word φ (u j) z‖) '' I = {0} by rw [this,csSup_singleton]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simp only [eq hz,sub_self,norm_zero]
      exact mem_singleton _
    rintro (rfl : y = 0)
    obtain ⟨z,hz⟩ := live
    exact ⟨z,hz,by simp only [eq hz,sub_self,norm_zero]⟩
  simp only [zero,Real.log_zero,neg_zero,zero_div,lt_self_iff_false] at hj

variable [Fintype A] [Nonempty A] {G : Generators A}
open DistinctPressure.PacketGain

def line_gap (u v : Scale.Support G.family.system m) : ℝ :=
  sSup (Set.range (fun x : unitInterval => dist (u.val • x) (v.val • x)))

def spell (u : Scale.Support G.family.system m) : List A :=
  History.letters (path (⟨m,u⟩ : Piece G)) 0 m

theorem spell_length (u : Scale.Support G.family.system m) :
    (spell (G:=G) u).length = m := History.letters_length _ _ _

theorem spell_distance (T : Lift.Trace G.map φ unitInterval)
    (u v : Scale.Support G.family.system m) (x : unitInterval) :
    ‖AnalyticOverlaps.Field.word φ (spell (G:=G) v) x -
      AnalyticOverlaps.Field.word φ (spell (G:=G) u) x‖ =
      dist (u.val • x) (v.val • x) := by
  rw [norm_sub_rev,← dist_eq_norm]
  unfold spell
  rw [evaluate_word T (⟨m,u⟩ : Piece G),evaluate_word T (⟨m,v⟩ : Piece G),
    Complex.isometry_ofReal.dist_eq]
  rfl

theorem spell_gap (T : Lift.Trace G.map φ unitInterval)
    (u v : Scale.Support G.family.system m) :
    wordGap φ (Lift.line unitInterval) (spell (G:=G) u) (spell (G:=G) v) =
      line_gap (G:=G) u v := by
  unfold wordGap line_gap
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,(spell_distance T u v ⟨x,hx⟩).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨_,x.property,rfl⟩,spell_distance T u v x⟩

end CutOverlaps.Tandem
end

/-! The two-history estimate in the normalized holomorphic and interval models. The input is the stated super-exponential logarithmic rate. The comparison length is arbitrary once sufficiently large. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open CutOverlaps.Components CutOverlaps.Phase CutOverlaps.History
open CutOverlaps.History.Sets.Shield
open MobiusOverlaps.Cuts
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval

open AnalyticOverlaps.Field

variable [Fintype A] [Nonempty A] {G : Generators A}

theorem line_unseparated (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    {l : ℕ → ℕ} (u v : ∀ j, Scale.Support G.family.system (l j))
    (rate : Tendsto (fun j => -Real.log (line_gap (G:=G) (u j) (v j)) / l j)
      atTop atTop) :
    ¬ ∃ D, Cylinder.Separated G D := by
  obtain ⟨φ,T⟩ := Lift.trace (Markers.interval G an).analytic
  have live : (unitInterval : Set ℝ).Nonempty := ⟨0,by simp⟩
  have compact : IsCompact (unitInterval : Set ℝ) := isCompact_Icc
  let P j := spell (G:=G) (u j)
  let Q j := spell (G:=G) (v j)
  have len (j) : (P j).length = l j := spell_length _
  have h := fast_log (u:=P) (v:=Q) (Lift.line_live live) (Lift.line_compact compact).isBounded
    (T.forward G.mapsTo) (fun j => (len j).trans (spell_length (G:=G) (v j)).symm)
    (by simpa only [P,Q,spell_gap T,spell_length] using rate)
  rintro ⟨D,sep⟩
  obtain ⟨j,ne,near,cheap,hj⟩ := (h.distinct.and (h.bound.and
    ((h.geometric (show 0 < (1/2:ℝ)^D by positivity)).and (h.grows.eventually sep)))).exists
  rw [len] at hj
  have same : u j = v j := by
    apply hj
    intro x
    rw [period,tolerance_nat,pow_mul,← spell_distance T (u j) (v j) x]
    exact (near x ⟨_,x.property,rfl⟩).trans (by rwa [len] at cheap)
  exact ne (by unfold P Q; rw [same]; exact fun _ _ => rfl)

theorem interval_of_gap (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ j, G.map j x = x)
    (np : ¬ Markers.Projective G.map)
    {l : ℕ → ℕ} (u v : ∀ j, Scale.Support G.family.system (l j))
    (rate : Tendsto (fun j => -Real.log (line_gap (G:=G) (u j) (v j)) / l j)
      atTop atTop) :
    ∃ r : Atlas G, ∀ᶠ m : ℕ in atTop, Every r.φ (Lift.line unitInterval) r.Δ m := by
  obtain ⟨r⟩ := atlas an moves np (line_unseparated an u v rate)
  exact ⟨r,interval r⟩

theorem disk_of_gap {K V : Set ℂ} {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {q : ℂ} (p : Setup F K D I V i q)
    (u v : ℕ → List A) (len : ∀ j, (u j).length = (v j).length)
    (rate : Tendsto (fun j => -Real.log (wordGap φ K (u j) (v j)) / (u j).length)
      atTop atTop) :
    ∃ r : Context φ I, ∀ᶠ m : ℕ in atTop, Every φ I r.Δ m := by
  have fast := fast_log p.core.live p.core.compact.isBounded p.core.forward len rate
  obtain ⟨r⟩ := AxisTools.setup_context p (crowded_of_fast p fast)
  exact ⟨r,disk r⟩

end CutOverlaps.Tandem
end
