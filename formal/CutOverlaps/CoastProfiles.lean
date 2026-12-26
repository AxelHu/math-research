import HolomorphicOverlaps.PlaneCloud
import HolomorphicOverlaps.PlaneDiskPower
import HolomorphicOverlaps.PlaneInterpolate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RealMultipliers.Univalent

/-! The local maps are only compared on the allowed disks. No map on
one such neighborhood is required to extend to a global inverse. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

structure Disks (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ) : Prop where
  op : IsOpen Ω
  conn : IsPreconnected Ω
  compact : IsCompact J
  live : J.Nonempty
  subset : J ⊆ Ω
  radius : ∀ i, 0 < A.radius i
  inside : ∀ i, A.disk i 0 ⊆ Ω
  disjoint : ∀ i j, i ≠ j → Disjoint (A.disk i 0) (A.disk j 0)
  univalent : ∀ s i, i ≠ b s → ∃ U, IsOpen U ∧ A.disk i 0 ⊆ U ∧
    DifferentiableOn ℂ (g s) U ∧ InjOn (g s) U
  strict : ∀ s i, i ≠ b s → ∀ z ∈ A.disk i 0, ‖deriv (g s) z‖ < 1
  image : ∀ s i, i ≠ b s → MapsTo (g s) (A.disk i 0) (A.disk s 0)
  apart : ∀ s i j, i ≠ b s → j ≠ b s → i ≠ j →
    Disjoint (g s '' A.disk i 0) (g s '' A.disk j 0)

structure Good (Ω J : Set ℂ) (H δ : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f Ω
  small : ∀ z ∈ Ω, ‖f z - z‖ ≤ δ
  moved : ∃ z ∈ J, (2 : ℝ)^(-H) ≤ ‖f z - z‖

def Edge (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ) (s : κ)
    (ε : ℝ) (f h : ℂ → ℂ) :=
  ∀ i, i ≠ b s → ∀ z ∈ A.disk i 0, ‖h (g s z) - g s (f z)‖ ≤ ε

def Estimates (A : Layout κ) (i : κ) (f : ℂ → ℂ) (e : ℝ) :=
  ∀ x ∈ A.disk i e, ∀ y ∈ A.disk i e,
    2*e*‖x-y‖ ≤ ‖f x-f y‖ ∧ ‖f x-f y‖ ≤ (1-e)*‖x-y‖

def Separated (A : Layout κ) (i j : κ) (f : ℂ → ℂ) (e : ℝ) :=
  ∀ x ∈ A.disk i 0, ∀ y ∈ A.disk j 0, e ≤ ‖f x - f y‖

structure Geometry (Ω J : Set ℂ) (A : Layout κ) (b : κ → κ) (g : κ → ℂ → ℂ) where
  raw : Disks Ω J A b g
  e : ℝ
  D : ℝ
  P : ℕ
  pos : 0 < e
  small : e < 1
  big : 1 ≤ D
  buffer : ∀ i, A.disk i e ⊆ Ω
  diam : ∀ i, ∀ x ∈ A.disk i 0, ∀ y ∈ A.disk i 0, ‖x-y‖ ≤ D
  bounds : ∀ s i, i ≠ b s → Estimates A i (g s) e
  gap : ∀ s i j, i ≠ b s → j ≠ b s → i ≠ j → Separated A i j (g s) e
  reach : ∀ i, Propagation.Reach Ω (A.disk i 0) J P

theorem Disks.center (a : Disks Ω J A b g) (i : κ) : A.center i ∈ A.disk i 0 := by
  exact mem_closedBall_self (by simpa using (a.radius i).le)

theorem Disks.enlarge (a : Disks Ω J A b g) (i : κ) {U : Set ℂ}
    (op : IsOpen U) (sub : A.disk i 0 ⊆ U) : ∃ u > 0, A.disk i u ⊆ U := by
  obtain ⟨t,p,h⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op sub
  refine ⟨t,p,?_⟩
  rw [Layout.disk,add_zero,cthickening_closedBall p.le (a.radius i).le,add_comm] at h
  exact h

theorem Disks.propagation (a : Disks Ω J A b g) (i : κ) :
    ∀ᶠ P : ℕ in atTop, Propagation.Reach Ω (A.disk i 0) J P := by
  have inside : A.center i ∈ interior (A.disk i 0) := by
    apply interior_maximal ball_subset_closedBall isOpen_ball
    exact mem_ball_self (by simpa using a.radius i)
  obtain ⟨N,_,reach⟩ := Propagation.compact_reach a.op a.conn
    ⟨_,a.inside i (a.center i),inside⟩ a.compact a.subset
  exact (eventually_ge_atTop N).mono (fun _ h => reach.mono h)

theorem disk_diameter (A : Layout κ) (i : κ) :
    ∀ᶠ D : ℝ in atTop, ∀ x ∈ A.disk i 0, ∀ y ∈ A.disk i 0, ‖x-y‖ ≤ D := by
  filter_upwards [eventually_ge_atTop (2 * A.radius i)] with D hd x hx y hy
  rw [← dist_eq_norm]
  have u := mem_closedBall.mp hx
  have v := mem_closedBall.mp hy
  linarith only [dist_triangle_right x y (A.center i),u,v,hd]

end CutOverlaps.Canopy
end

/-! A finite-height obstruction pays an edge at one endpoint.
The weight of a label depends only on the state at its own endpoint. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {i j : κ} {d : ℕ} {P Q : κ → ℕ → Prop}

def Active (P : κ → ℕ → Prop) (d : ℕ) := ∃ i k, k ≤ d ∧ P i k

def Leads (P : κ → ℕ → Prop) (d : ℕ) (i : κ) :=
  ∃ k ≤ d, P i k ∧ ∀ a, a ≠ i → ∀ l ≤ d, P a l → l < k

def vote (P : κ → ℕ → Prop) (d : ℕ) (i : κ) : ℝ :=
  if Leads P d i then 1 else 0

theorem Leads.active (lead : Leads P d i) : Active P d :=
  ⟨i,lead.choose,lead.choose_spec.1,lead.choose_spec.2.1⟩

theorem Leads.unique (p : Leads P d i) (q : Leads P d j) : i = j := by
  obtain ⟨k,hk,a,h⟩ := p
  obtain ⟨l,hl,b,g⟩ := q
  by_contra ne
  exact (h _ (Ne.symm ne) _ hl b).not_ge (g _ ne _ hk a).le

theorem vote_pos (P : κ → ℕ → Prop) (d : ℕ) (i : κ) : 0 ≤ vote P d i := by
  unfold vote
  split <;> simp

theorem vote_sum [Fintype κ] (P : κ → ℕ → Prop) (d : ℕ) : ∑ i, vote P d i ≤ 1 := by
  by_cases h : ∃ i, Leads P d i
  · obtain ⟨i,p⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [vote,p]
    · exact fun j _ ne => if_neg (fun q => ne (Leads.unique q p))
    · simp
  push Not at h
  simp [vote,h]

def Advances (P Q : κ → ℕ → Prop) (d : ℕ) (i j : κ) :=
  ∀ a, a ≠ i → ∀ k < d, P a k → Q j (k+1)

theorem leader (left : ∀ a, ¬ P a d) (right : ∀ a, ¬ Q a d)
    (forward : Advances P Q d i j) (reverse : Advances Q P d j i)
    (live : Active P d ∨ Active Q d) : Leads P d i ∨ Leads Q d j := by
  let T := fun k => (∃ a, P a k) ∨ (∃ a, Q a k)
  have e : ∃ k ≤ d, T k := by
    rcases live with ⟨a,k,hk,p⟩|⟨a,k,hk,p⟩
    · exact ⟨k,hk,.inl ⟨a,p⟩⟩
    exact ⟨k,hk,.inr ⟨a,p⟩⟩
  obtain ⟨k,hk,t⟩ := e
  let m := Nat.findGreatest T d
  have max (l : ℕ) (hl : l ≤ d) (q : T l) : l ≤ m := Nat.le_findGreatest hl q
  have hm : m ≤ d := Nat.findGreatest_le _
  have step (U V : κ → ℕ → Prop) (a b : κ) (stop : ∀ s, ¬ U s d)
      (one : Advances U V d a b)
      (new : ∀ s l, V s l → T l)
      (atMax : ∃ s, U s m) : Leads U d a := by
    have cut (s) (ne : s ≠ a) (l) (hl : l ≤ d) (p : U s l) : l < m := by
      have lt : l < d := hl.lt_of_ne (fun h => stop s (h ▸ p))
      exact max _ lt (new b _ (one _ ne _ lt p))
    obtain ⟨s,p⟩ := atMax
    have eq : s = a := Classical.byContradiction fun ne => (lt_irrefl m) (cut _ ne m hm p)
    exact ⟨m,hm,eq ▸ p,cut⟩
  rcases (show T m from Nat.findGreatest_spec hk t) with a|a
  · exact .inl (step P Q i j left forward
      (fun s _ p => .inr ⟨s,p⟩) a)
  exact .inr (step Q P j i right reverse
    (fun s _ p => .inl ⟨s,p⟩) a)

end CutOverlaps.Canopy
end

/-! Packing counts are capped, so we do not need a covering-number
estimate. The destination cap is inactive whenever there is no
cluster at the destination. -/

noncomputable section
open Set HolomorphicOverlaps
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {P Q : ℂ → Prop} {v w : ℝ} {n m : ℕ}

def pack (P : ℂ → Prop) (n : ℕ) (v : ℝ) :=
  Nat.findGreatest (fun k => Cloud P k v) n

theorem pack_le (P : ℂ → Prop) (n : ℕ) (v : ℝ) : pack P n v ≤ n :=
  Nat.findGreatest_le _

theorem le_pack (h : Cloud P m v) (hm : m ≤ n) : m ≤ pack P n v :=
  Nat.le_findGreatest hm h

theorem pack_witness (P : ℂ → Prop) (n : ℕ) (v : ℝ) :
    Cloud P (pack P n v) v := by
  have zero : Cloud P 0 v := ⟨∅,rfl,by simp,by simp⟩
  exact Nat.findGreatest_spec (P := fun k => Cloud P k v) (Nat.zero_le n) zero

theorem pack_trim (h : Cloud P m v) (le : n ≤ m) (good : ∀ x, P x → Q x) :
    Cloud Q n v := by
  obtain ⟨T,card,mem,sep⟩ := h
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show n ≤ T.card by rwa [card])
  exact ⟨S,size,fun x hx => good x (mem x (sub hx)),
    fun x hx y hy => sep x (sub hx) y (sub hy)⟩

theorem pack_transfer (U : κ → ℂ → Prop) (V : ℂ → Prop) (G : ℂ → ℂ)
    (S : Finset κ) (pos : 0 < w)
    (move : ∀ i ∈ S, ∀ x, U i x → V (G x))
    (same : ∀ i ∈ S, ∀ x, U i x → ∀ y, U i y → v ≤ ‖x-y‖ → w ≤ ‖G x - G y‖)
    (other : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, U i x → ∀ y, U j y → w ≤ ‖G x - G y‖)
    (short : ¬ Cloud V n w) :
    ∑ i ∈ S, pack (U i) n v ≤ pack V n w := by
  choose Z card mem sep using fun i => pack_witness (U i) n v
  let Y i := (Z i).image G
  have size (i) (hi : i ∈ S) : (Y i).card = pack (U i) n v := by
    rw [← card]
    apply Finset.card_image_iff.mpr
    intro x hx y hy eq
    by_contra ne
    have p := same i hi x (mem i x hx) y (mem i y hy) (sep i x hx y hy ne)
    rw [eq,sub_self,norm_zero] at p
    exact pos.not_ge p
  have dist (i) (hi : i ∈ S) (j) (hj : j ∈ S) (x) (hx : x ∈ Y i)
      (y) (hy : y ∈ Y j) (ne : i ≠ j ∨ x ≠ y) : w ≤ ‖x-y‖ := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    by_cases eq : i = j
    · subst j
      have ab : a ≠ b := fun h => ne.elim (· rfl) (· (congrArg G h))
      exact same i hi a (mem i a ha) b (mem i b hb) (sep i a ha b hb ab)
    exact other i hi j hj eq a (mem i a ha) b (mem j b hb)
  have apart : (↑S : Set κ).PairwiseDisjoint Y := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have p := dist _ hi _ hj x hx x hy (.inl ne)
    rw [sub_self,norm_zero] at p
    exact pos.not_ge p
  have cloud : Cloud V (∑ i ∈ S, pack (U i) n v) w := by
    refine ⟨S.biUnion Y,(Finset.card_biUnion apart).trans (Finset.sum_congr rfl size),?_,?_⟩
    · intro z hz
      obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact move i hi x (mem i x hx)
    intro x hx y hy ne
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
    exact dist i hi j hj x hx y hy (.inr ne)
  apply le_pack cloud
  exact le_of_not_ge fun h => short (pack_trim cloud h (fun _ hx => hx))

end CutOverlaps.Canopy
end

/-! Extract a common small constant for the buffer, separation,
co-Lipschitz bound, and contraction gap. The inverse branches used
here are local to a single source disk. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}

private theorem small_enough {u : ℝ} (hu : 0 < u) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), e < u :=
  (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds

namespace Disks

variable (a : Disks Ω J A b g)
include a

theorem buffer (i : κ) : ∀ᶠ e in 𝓝[>] (0:ℝ), A.disk i e ⊆ Ω := by
  obtain ⟨u,p,h⟩ := a.enlarge i a.op (a.inside i)
  exact (small_enough p).mono (fun _ le => (A.disk_mono i le.le).trans h)

theorem contraction (s i : κ) (hi : i ≠ b s) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Estimates A i (g s) e := by
  obtain ⟨U,op,sub,diff,inj⟩ := a.univalent s i hi
  have an := diff.analyticOnNhd op
  let V := U ∩ {z | ‖deriv (g s) z‖ < 1}
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (op.mem_nhds hx.1)
      ((an.deriv x hx.1).continuousAt.norm (gt_mem_nhds hx.2))
  obtain ⟨u,p,h⟩ := a.enlarge i ov (fun z hz => ⟨sub hz,a.strict s i hi z hz⟩)
  have sub' : A.disk i u ⊆ U := fun _ hx => (h hx).1
  have live : (A.disk i u).Nonempty := ⟨_,A.disk_mono i p.le (a.center i)⟩
  have hc : IsCompact (A.disk i u) := isCompact_closedBall _ _
  obtain ⟨l,pl,low⟩ := compact_lower hc live (an.mono sub') (inj.mono sub')
    (fun _ hz => RealMultipliers.no_critical op an inj (sub' hz))
  obtain ⟨z,hz,high⟩ := hc.exists_isMaxOn live ((an.deriv.mono sub').continuousOn.norm)
  have hz' : 0 < 1 - ‖deriv (g s) z‖ := sub_pos.mpr (h hz).2
  filter_upwards [small_enough p,small_enough (half_pos pl),small_enough hz'] with
    e hu hl hm x hx y hy
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : 2*e ≤ l) (norm_nonneg _)).trans
      (low x (A.disk_mono i hu.le hx) y (A.disk_mono i hu.le hy))
  apply (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le _ _ hy hx
  · exact fun w hw => (an w (sub' (A.disk_mono i hu.le hw))).differentiableAt
  intro w hw
  exact (high (A.disk_mono i hu.le hw)).trans (by linarith only [hm])

theorem compact_image (s i : κ) (hi : i ≠ b s) :
    IsCompact (g s '' A.disk i 0) := by
  obtain ⟨U,_,sub,diff,_⟩ := a.univalent s i hi
  exact (isCompact_closedBall _ _).image_of_continuousOn (diff.continuousOn.mono sub)

theorem separation (s i j : κ) (hi : i ≠ b s) (hj : j ≠ b s) (ne : i ≠ j) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated A i j (g s) e := by
  have hc := (a.compact_image s i hi).prod (a.compact_image s j hj)
  have live (i) : (g s '' A.disk i 0).Nonempty := ⟨_,mem_image_of_mem (g s) (a.center i)⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,minimum⟩ := hc.exists_isMinOn ((live i).prod (live j))
    (f := fun z => ‖z.1-z.2‖) (continuous_fst.sub continuous_snd).norm.continuousOn
  have p : 0 < ‖x-y‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr fun h => disjoint_left.mp (a.apart s i j hi hj ne) hx (h.symm ▸ hy)
  filter_upwards [small_enough p] with e he u hu v hv
  exact he.le.trans (minimum (a := (g s u,g s v))
    ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv⟩)

theorem geometry [Finite κ] : Nonempty (Geometry Ω J A b g) := by
  obtain ⟨P,reach⟩ := (eventually_all.mpr a.propagation).exists
  obtain ⟨D,big,diam⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr (disk_diameter A))).exists
  have con : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s i, i ≠ b s → Estimates A i (g s) e := by
    simp only [eventually_all]
    exact a.contraction
  have sep : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s i j, i ≠ b s → j ≠ b s → i ≠ j →
      Separated A i j (g s) e := by
    simp only [eventually_all]
    exact a.separation
  obtain ⟨e,pos,small,buf,bd,sp⟩ := (eventually_mem_nhdsWithin.and
    ((small_enough zero_lt_one).and ((eventually_all.mpr a.buffer).and (con.and sep)))).exists
  exact ⟨⟨a,e,D,P,pos,small,big,buf,diam,bd,sp,reach⟩⟩

end Disks

end CutOverlaps.Canopy
end

/-! Aggregate disk counts over the separation scales. Along a directed
edge, every count from an allowed disk can be sent into the target
disk at the next scale. Summing this inequality costs only one endpoint
count. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} [Fintype κ] {i j : κ}
    {T n : ℕ} {A B : κ → ℕ → ℕ} {θ : ℝ}

def mass (A : κ → ℕ → ℕ) (T : ℕ) (i : κ) : ℝ := ∑ t ∈ Finset.range T, (A i t : ℝ)

def total (A : κ → ℕ → ℕ) (T : ℕ) := ∑ i, mass A T i

def share (A : κ → ℕ → ℕ) (T n : ℕ) (i : κ) : ℝ := (mass A T i + n)/total A T

def Carries (A B : κ → ℕ → ℕ) (T : ℕ) (i j : κ) :=
  ∀ t < T, ∑ a, A a t ≤ A i t + B j (t+1)

omit [Fintype κ] in
theorem mass_nn (A : κ → ℕ → ℕ) (T : ℕ) (i : κ) : 0 ≤ mass A T i := by
  unfold mass
  positivity

theorem mass_le (A : κ → ℕ → ℕ) (T : ℕ) (i : κ) : mass A T i ≤ total A T :=
  Finset.single_le_sum (f := mass A T) (fun a _ => mass_nn A T a) (Finset.mem_univ i)

theorem share_nn (A : κ → ℕ → ℕ) (T n : ℕ) (i : κ) : 0 ≤ share A T n i :=
  div_nonneg (add_nonneg (mass_nn _ _ _) (Nat.cast_nonneg _))
    ((mass_nn _ _ i).trans (mass_le _ _ _))

theorem share_sum (p : 0 < total A T) (bound : Fintype.card κ * (n:ℝ) ≤ θ * total A T) :
    ∑ i, share A T n i ≤ 1+θ := by
  simp only [share,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ p,add_mul,one_mul]
  exact add_le_add le_rfl bound

theorem Carries.bound (a : Carries A B T i j) (h : B j T ≤ n) :
    total A T ≤ mass A T i + mass B T j + n := by
  have step : ∀ t ∈ Finset.range T, ∑ x, (A x t : ℝ) ≤ A i t + (B j (t+1) : ℝ) := by
    intro t ht
    exact_mod_cast a t (Finset.mem_range.mp ht)
  have le := Finset.sum_le_sum step
  rw [Finset.sum_comm,Finset.sum_add_distrib] at le
  have e := Finset.sum_range_succ' (fun t => (B j t : ℝ)) T
  rw [Finset.sum_range_succ] at e
  have small : (B j T : ℝ) ≤ n := by exact_mod_cast h
  unfold total mass
  linarith only [le,e,small,Nat.cast_nonneg (α := ℝ) (B j 0)]

theorem pay_single (a : Carries A B T i j) (h : B j T ≤ n)
    (p : 0 < total A T) (q : ¬ 0 < total B T) : 1 ≤ share A T n i := by
  apply (one_le_div p).mpr
  linarith only [a.bound h,mass_le B T j,q]

theorem pay_pair (a : Carries A B T i j) (b : Carries B A T j i)
    (a' : A i T ≤ n) (b' : B j T ≤ n)
    (p : 0 < total A T) (q : 0 < total B T) :
    1 ≤ share A T n i + share B T n j := by
  have hm : 0 < max (total A T) (total B T) := p.trans_le (le_max_left _ _)
  have le : max (total A T) (total B T) ≤ (mass A T i + n) + (mass B T j + n) := by
    apply max_le <;> linarith only [a.bound b',b.bound a',Nat.cast_nonneg (α := ℝ) n]
  have hi := (one_le_div hm).mpr le
  rw [add_div] at hi
  exact hi.trans (add_le_add
    (div_le_div_of_nonneg_left (add_nonneg (mass_nn _ _ _) (Nat.cast_nonneg _)) p
      (le_max_left _ _))
    (div_le_div_of_nonneg_left (add_nonneg (mass_nn _ _ _) (Nat.cast_nonneg _)) q
      (le_max_right _ _)))

end CutOverlaps.Canopy
end

/-! There are three possibilities at a vertex. Either a cluster and
a moved point travel together, or each disk contains only a bounded
number of separated quiet points, or no point is quiet at all. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Canopy

structure Profile (κ : Type*) where
  high : κ → ℕ → Prop
  count : κ → ℕ → ℕ
  low : κ → ℕ → Prop

structure Times where
  high : ℕ
  scale : ℕ
  size : ℕ
  low : ℕ

namespace Profile
variable {κ : Type*} [Fintype κ] {i j : κ}
    {t : Times} {P Q : Profile κ} {θ : ℝ}

def weight (P : Profile κ) (t : Times) (i : κ) : ℝ :=
  if Active P.high t.high then vote P.high t.high i
  else if 0 < total P.count t.scale then share P.count t.scale t.size i
  else vote P.low t.low i

structure Valid (P : Profile κ) (t : Times) (θ : ℝ) : Prop where
  stop : ∀ a, ¬ P.high a t.high
  last : ∀ a, P.count a t.scale ≤ t.size
  budget : 0 < total P.count t.scale → Fintype.card κ * (t.size:ℝ) ≤ θ * total P.count t.scale
  start : Active P.low t.low
  finite : ¬ 0 < total P.count t.scale → ∀ a, ¬ P.low a t.low

structure Step (P Q : Profile κ) (t : Times) (i j : κ) : Prop where
  high : Advances P.high Q.high t.high i j
  middle : ¬Active Q.high t.high → Carries P.count Q.count t.scale i j
  low : Advances P.low Q.low t.low i j

theorem weight_nn (P : Profile κ) (t : Times) (i : κ) : 0 ≤ P.weight t i := by
  unfold weight
  split_ifs
  · exact vote_pos _ _ _
  · exact share_nn _ _ _ _
  exact vote_pos _ _ _

theorem Valid.sum (p : Valid P t θ) (h : 0 ≤ θ) :
    ∑ i, P.weight t i ≤ 1+θ := by
  have le : (1 : ℝ) ≤ 1+θ := le_add_of_nonneg_right h
  by_cases a : Active P.high t.high
  · simpa only [weight,if_pos a] using (vote_sum P.high t.high).trans le
  by_cases b : 0 < total P.count t.scale
  · simpa only [weight,if_neg a,if_pos b] using share_sum b (p.budget b)
  simpa only [weight,if_neg a,if_neg b] using (vote_sum P.low t.low).trans le

theorem full (p : Leads P.high t.high i) : P.weight t i = 1 := by
  rw [weight,if_pos p.active,vote,if_pos p]

theorem covers (p : Valid P t θ) (q : Valid Q t θ)
    (x : Step P Q t i j) (y : Step Q P t j i) : 1 ≤ P.weight t i + Q.weight t j := by
  by_cases live : Active P.high t.high ∨ Active Q.high t.high
  · rcases leader p.stop q.stop x.high y.high live with left|right
    · rw [full left]
      exact le_add_of_nonneg_right (weight_nn _ _ _)
    rw [full right]
    exact le_add_of_nonneg_left (weight_nn _ _ _)
  obtain ⟨a,b⟩ := not_or.mp live
  have forward := x.middle b
  have reverse := y.middle a
  unfold weight
  rw [if_neg a,if_neg b]
  by_cases u : 0 < total P.count t.scale
  · rw [if_pos u]
    by_cases v : 0 < total Q.count t.scale
    · rw [if_pos v]
      exact pay_pair forward reverse (p.last i) (q.last j) u v
    rw [if_neg v]
    exact (pay_single forward (q.last j) u v).trans (le_add_of_nonneg_right (vote_pos _ _ _))
  rw [if_neg u]
  by_cases v : 0 < total Q.count t.scale
  · rw [if_pos v]
    exact (pay_single reverse (p.last i) v u).trans (le_add_of_nonneg_left (vote_pos _ _ _))
  rw [if_neg v]
  rcases leader (p.finite u) (q.finite v) x.low y.low (.inl p.start) with left|right
  · rw [vote,if_pos left]
    exact le_add_of_nonneg_right (vote_pos _ _ _)
  have vp : vote Q.low t.low j = 1 := if_pos right
  rw [vp]
  exact le_add_of_nonneg_left (vote_pos _ _ _)

end Profile

end CutOverlaps.Canopy
end

/-! The constants in a profile are indexed by the geometry, the
displacement lower bound, the tolerance, and the number of labels.
The high cutoff compares a transported witness with interpolation.
The low cutoff simply ensures that a cold point is quiet. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}
variable {D θ : ℝ} {P r' : ℕ}

def level (P L : ℕ) : ℝ := (1/2:ℝ)^(P*L)

def gap (e : ℝ) (k : ℕ) := e * e^k

def width (e D : ℝ) (k : ℕ) := D * (1-e)^k

structure Schedule (e D H θ ε : ℝ) (P r : ℕ) where
  t : Times
  L : ℕ
  σ : ℝ
  factor : ℝ
  long : H < L
  size : 0 < t.size
  scales : 0 < t.scale
  cost : (r:ℝ)*t.size ≤ θ*t.scale
  quiet : 0 < σ
  move : ε ≤ e*(σ/2)
  faint : σ ≤ e^t.high * level P L
  late : (1-e)^t.low ≤ σ/2
  one : 1 ≤ factor
  enough : (2 / gap e (t.scale+t.high)) * width e D t.high ≤ factor
  cutoff : t.size * factor^t.size * σ + ((2/e)*width e D t.high)^t.size * 1 <
    e^t.high * level P L

namespace Schedule

variable (w : Schedule e D H θ ε P r')

def quietAt (f : ℂ → ℂ) (A : Layout κ) (i : κ) (z : ℂ) :=
  z ∈ A.disk i 0 ∧ ‖f z-z‖ ≤ w.σ

def high (f : ℂ → ℂ) (A : Layout κ) (i : κ) (k : ℕ) :=
  ∃ x ∈ A.disk i 0, e^k * level P w.L ≤ ‖f x-x‖ ∧
    Cloud (fun z => z ∈ A.disk i 0 ∧ ‖f z-z‖ ≤ w.σ ∧ ‖z-x‖ ≤ width e D k)
      w.t.size (gap e (w.t.scale+k))

def count (f : ℂ → ℂ) (A : Layout κ) (i : κ) (k : ℕ) :=
  pack (w.quietAt f A i) w.t.size (gap e k)

def low (f : ℂ → ℂ) (A : Layout κ) (i : κ) (k : ℕ) :=
  ∃ x ∈ A.disk i 0, ‖f x-x‖ ≤ w.σ/2+(1-e)^k

def profile (f : ℂ → ℂ) (A : Layout κ) : Profile κ :=
  ⟨w.high f A,w.count f A,w.low f A⟩

end Schedule

theorem gap_pos (he : 0 < e) (k : ℕ) : 0 < gap e k :=
  mul_pos he (pow_pos he _)

theorem gap_mono (he : 0 < e) (hi : e < 1) (h : m ≤ n) : gap e n ≤ gap e m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hi.le h) he.le

theorem gap_step (e : ℝ) (k : ℕ) : gap e (k+1) = e * gap e k := by
  unfold gap
  rw [pow_succ']

end CutOverlaps.Canopy
end

/-! A fixed cluster size suffices. The only scales which vary with
the profile are the propagation length and the number of packing
scales. They add in the logarithm of the required precision. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.Canopy

variable {κ : Type*} {A : Layout κ} {s i j : κ} {b : κ → κ} {g : κ → ℂ → ℂ}
    {Ω J : Set ℂ} {f h : ℂ → ℂ} {H ε τ δ ρ c e r : ℝ}
    {k m n d : ℕ}
variable {D θ : ℝ} {P r' : ℕ}

def amplification (e D : ℝ) := 1 + (2/e) * D

structure Fixed (e D : ℝ) where
  N : ℕ
  S : ℕ
  W : ℕ
  pos : 0 < e
  small : e < 1
  big : 1 ≤ D
  size : 0 < N
  decay : (1-e)^N ≤ e*(1/2)
  coeff : (N:ℝ) * amplification e D ^ N * (1/2:ℝ)^S ≤ 1/4
  digits : (1/2:ℝ)^W ≤ e/8

theorem power_cut {x y : ℝ} (h : 0 ≤ x) (small : x < 1) (p : 0 < y) :
    ∃ n : ℕ, 0 < n ∧ x^n ≤ y := by
  obtain ⟨n,hn,lt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h small).eventually (gt_mem_nhds p))).exists
  exact ⟨n,hn,lt.le⟩

theorem amplify (p : 0 < e) (big : 1 ≤ D) : 1 ≤ amplification e D := by
  have := zero_lt_one.trans_le big
  exact le_add_of_nonneg_right (by positivity)

theorem fixed (p : 0 < e) (small : e < 1) (big : 1 ≤ D) : Nonempty (Fixed e D) := by
  obtain ⟨N,pn,decay⟩ := power_cut (sub_nonneg.mpr small.le) (sub_lt_self (1:ℝ) p)
    (show 0 < e*(1/2) by positivity)
  have pos : 0 < amplification e D := zero_lt_one.trans_le (amplify p big)
  have base : 0 < (N:ℝ) * amplification e D ^ N := by positivity
  obtain ⟨S,_,coeff⟩ := power_cut (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 0 < 1/4/((N:ℝ) * amplification e D ^ N) by positivity)
  obtain ⟨W,_,digits⟩ := power_cut (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 0 < e/8 by positivity)
  exact ⟨⟨N,S,W,p,small,big,pn,decay,(le_div_iff₀' base).mp coeff,digits⟩⟩

def interpolation (e D : ℝ) (T K : ℕ) := amplification e D / e^(T+K)
def loss (N T K : ℕ) := (T+K)*N+K
def threshold (e : ℝ) (N T K : ℕ) := (1/2:ℝ)^K * e^(loss N T K)

namespace Fixed

variable (a : Fixed e D)
include a

theorem one (T K : ℕ) : 1 ≤ interpolation e D T K := by
  apply (one_le_div (pow_pos a.pos _)).mpr
  exact (pow_le_one₀ a.pos.le a.small.le).trans (amplify a.pos a.big)

theorem enough (T K : ℕ) :
    (2/gap e (T+K))*width e D K ≤ interpolation e D T K := by
  have pos := a.pos
  have hd := zero_lt_one.trans_le a.big
  calc
    _ = ((2/e)*D*(1-e)^K)/e^(T+K) := by
      unfold gap width
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_pos a.pos _).le
      apply (mul_le_of_le_one_right (by positivity : 0 ≤ (2/e)*D)
        (pow_le_one₀ (sub_nonneg.mpr a.small.le) (sub_le_self _ a.pos.le))).trans
      exact le_add_of_nonneg_left zero_le_one

theorem faint (P L T : ℕ) :
    threshold e a.N T (P*L+a.S) ≤ e^(P*L+a.S) * level P L := by
  rw [threshold,mul_comm]
  exact mul_le_mul
    (pow_le_pow_of_le_one a.pos.le a.small.le (Nat.le_add_left _ _))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _))
    (by positivity) (pow_pos a.pos _).le

theorem positive (T K : ℕ) : 0 < threshold e a.N T K := by
  have := a.pos
  unfold threshold
  positivity

theorem small_factor : amplification e D ^ a.N * (1/2:ℝ)^a.S ≤ 1/4 := by
  apply le_trans _ a.coeff
  have amp : 0 < amplification e D := zero_lt_one.trans_le (amplify a.pos a.big)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast a.size)) (by positivity)

end Fixed

end CutOverlaps.Canopy
end

/-! Propagation provides a moved point on every disk. Interpolation
then rules out the last high level. Absence of any high level bounds
the number of quiet points throughout all counting scales. -/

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

theorem unit (hf : Good Ω J H q.e f) : Propagation.UnitBound Ω (fun z => f z-z) :=
  ⟨hf.diff.sub differentiableOn_id,fun z hz => (hf.small z hz).trans q.small.le⟩

theorem witness (hf : Good Ω J H q.e f) (i : κ) :
    ∃ z ∈ A.disk i 0, level q.P w.L ≤ ‖f z-z‖ := by
  by_contra! bad
  obtain ⟨z,hz,move⟩ := hf.moved
  have le := q.reach i (fun z => f z-z) (q.unit hf) w.L
    (fun x hx => (bad x hx).le) z hz
  have lt : (1/2:ℝ)^w.L < 2^(-H) := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg w.long)
  exact lt.not_ge (move.trans le)

theorem stop (hf : Good Ω J H q.e f) (i : κ) : ¬ w.high f A i w.t.high := by
  rintro ⟨x,hx,hx',cloud⟩
  have buf : Buffered (fun z => f z-z) (A.center i) (A.radius i) q.e 1 :=
    ⟨(q.unit hf).diff.mono (q.buffer i),
      fun z hz => (q.unit hf).bound z (q.buffer i hz)⟩
  have disk : A.disk i 0 = closedBall (A.center i) (A.radius i) := by
    rw [Layout.disk,add_zero]
  rw [disk] at hx cloud
  exact w.cutoff.not_ge (hx'.trans (buf.interpolate q.pos w.quiet.le
    (gap_pos q.pos _) w.one w.enough hx cloud))

theorem short (hf : Good Ω J H q.e f) (i : κ) (dead : ¬ Active (w.high f A) w.t.high)
    (hi : k ≤ w.t.scale) : ¬ Cloud (w.quietAt f A i) w.t.size (Canopy.gap q.e k) := by
  intro cluster
  obtain ⟨x,hx,move⟩ := q.witness w hf i
  apply dead
  refine ⟨i,0,Nat.zero_le _,x,hx,?_,?_⟩
  · rwa [pow_zero,one_mul]
  simp only [Nat.add_zero,width,pow_zero,mul_one]
  exact pack_trim (cluster.smaller (gap_mono q.pos q.small hi)) le_rfl
    (fun z hz => ⟨hz.1,hz.2,q.diam i z hz.1 x hx⟩)

theorem cold [Nonempty κ] (hf : Good Ω J H q.e f) : Active (w.low f A) w.t.low := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  refine ⟨i,0,Nat.zero_le _,A.center i,q.raw.center i,?_⟩
  rw [pow_zero]
  exact ((hf.small _ (q.raw.inside i (q.raw.center i))).trans q.small.le).trans
    (le_add_of_nonneg_left (half_pos w.quiet).le)

theorem count_live [Fintype κ] {x : ℂ} (hx : w.quietAt f A i x) :
    (w.t.scale:ℝ) ≤ total (w.count f A) w.t.scale := by
  calc
    _ = ∑ _ ∈ Finset.range w.t.scale, (1:ℝ) := by simp
    _ ≤ mass (w.count f A) w.t.scale i := by
      apply Finset.sum_le_sum
      intro k _
      exact_mod_cast le_pack (Cloud.single hx (Canopy.gap q.e k)) w.size
    _ ≤ _ := mass_le _ _ _

theorem count_dead [Fintype κ] (empty : ¬ ∃ i z, w.quietAt f A i z) :
    total (w.count f A) w.t.scale = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro k _
  rw [Nat.cast_eq_zero]
  by_contra ne
  obtain ⟨Z,hZ,mem,_⟩ := pack_witness (w.quietAt f A i) w.t.size (Canopy.gap q.e k)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card from hZ.symm ▸ Nat.pos_of_ne_zero ne)
  exact empty ⟨i,z,mem z hz⟩

variable [Fintype κ] (v : Schedule q.e q.D H θ ε q.P (Fintype.card κ))

theorem valid [Nonempty κ] (hf : Good Ω J H q.e f) (ht : 0 ≤ θ) :
    (v.profile f A).Valid v.t θ := by
  refine ⟨q.stop v hf,fun _ => pack_le _ _ _,?_,q.cold v hf,?_⟩
  · intro pos
    by_cases live : ∃ i z, v.quietAt f A i z
    · obtain ⟨i,z,hz⟩ := live
      exact v.cost.trans (mul_le_mul_of_nonneg_left (q.count_live v hz) ht)
    exact (pos.ne (q.count_dead v live).symm).elim
  intro dead i
  rintro ⟨x,hx,low⟩
  have quiet : v.quietAt f A i x := ⟨hx,low.trans (by linarith only [v.late])⟩
  exact dead ((Nat.cast_pos.mpr v.scales).trans_le (q.count_live v quiet))

end Geometry

end CutOverlaps.Canopy
end
