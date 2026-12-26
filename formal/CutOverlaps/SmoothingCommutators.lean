import CutOverlaps.RotationRepresentations

/-! A compact image of products of commutators, together with the sum of their input displacements. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

theorem drift (x y : H) : dist (x*y) 1 ≤ dist x 1 + dist y 1 := by
  have e : dist (x*y) (1*1) ≤ dist x 1 + dist y 1 := mul_dist x.val y.val 1 1
  rwa [one_mul] at e

theorem invariant (g u : H) : dist (g*u*g⁻¹) 1 = dist u 1 := by
  have left : dist (g*u) (g*1) = dist u 1 := Rotor.left g.val u.val 1
  have right : dist (g*u*g⁻¹) (g*1*g⁻¹) = dist (g*u) (g*1) := Rotor.right g.val⁻¹ _ _
  simpa only [mul_one,mul_inv_cancel] using right.trans left

theorem commutator_size (g u : H) : dist ⁅g,u⁆ 1 ≤ 2 * dist u 1 := by
  rw [commutatorElement_def]
  refine (drift _ _).trans_eq ?_
  have inv : dist u⁻¹ 1 = dist u 1 := by
    simpa only [inv_one] using CompactTurn.inverse u.val 1
  rw [invariant,inv,two_mul]

def join (g : H) (p : H × H × ℝ) : H × ℝ :=
  (⁅g,p.1⁆ * p.2.1,dist p.1 1 + p.2.2)

def table : List H → Set (H × ℝ)
  | [] => {(1,0)}
  | g::s => join g '' (univ ×ˢ table s)

theorem table_compact [CompactSpace H] (s : List H) : IsCompact (table s) := by
  induction s with
  | nil => exact isCompact_singleton
  | cons g s h =>
    have con : Continuous (join g) := by
      unfold join
      simp only [commutatorElement_def]
      fun_prop
    exact (isCompact_univ.prod h).image con

theorem start (s : List H) : ((1,0) : H × ℝ) ∈ table s := by
  induction s with
  | nil => exact mem_singleton _
  | cons g s h =>
    exact ⟨(1,1,0),⟨mem_univ _,h⟩,by simp [join]⟩

theorem algebraic {s : List H} {x : H} (h : (x,t) ∈ table s) : x.val ∈ ⁅H,H⁆ := by
  induction s generalizing x t with
  | nil =>
    change (x,t) ∈ ({(1,0)} : Set (H × ℝ)) at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
    exact Subgroup.one_mem _
  | cons g s ih =>
    obtain ⟨⟨v,y,a⟩,⟨_,hy⟩,e⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator g.property v.property) (ih hy)

theorem paid {s : List H} {x : H} (h : (x,t) ∈ table s) : 0 ≤ t := by
  induction s generalizing x t with
  | nil =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
    exact le_rfl
  | cons g s ih =>
    obtain ⟨⟨v,y,a⟩,⟨_,hy⟩,e⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact add_nonneg dist_nonneg (ih hy)

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! Vary one input. Only two extra conjugations by elements near the identity enter the first-order calculation. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

def nudge (a b g v : H) :=
  a * ((g*v*g⁻¹) * (b*v⁻¹*b⁻¹)) * a⁻¹

theorem adjust {s : List H} {x g : H} (h : (x,t) ∈ table s) (hg : g ∈ s) :
    ∃ a b : H, dist a 1 ≤ 2*t ∧ dist b 1 ≤ 2*t ∧
      ∀ v : H, ∃ u ≤ t + dist v 1, (nudge a b g v * x,u) ∈ table s := by
  induction s generalizing x t with
  | nil => simp at hg
  | cons k s ih =>
    obtain ⟨⟨w,z,d⟩,⟨_,hz⟩,e⟩ := h
    change (z,d) ∈ table s at hz
    change (⁅k,w⁆ * z,dist w 1 + d) = (x,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have pd := paid hz
    have pw : 0 ≤ dist w 1 := dist_nonneg
    have size := commutator_size k w
    rcases List.mem_cons.mp hg with rfl|hg
    · refine ⟨1,⁅g,w⁆,by rw [dist_self]; positivity,by linarith only [pd,size],?_⟩
      intro v
      refine ⟨dist (v*w) 1+d,by linarith only [drift v w],?_⟩
      refine ⟨(v*w,z,d),⟨mem_univ _,hz⟩,?_⟩
      refine Prod.ext ?_ rfl
      change ⁅g,v*w⁆ * z = nudge 1 ⁅g,w⁆ g v * (⁅g,w⁆ * z)
      simp only [nudge,commutatorElement_def]
      group
    obtain ⟨a,b,ha,hb,h⟩ := ih hz hg
    refine ⟨⁅k,w⁆ * a,b,by linarith only [drift ⁅k,w⁆ a,size,ha],
      by linarith only [pw,hb],?_⟩
    intro v
    obtain ⟨u,hu,ok⟩ := h v
    refine ⟨dist w 1+u,by linarith only [hu],?_⟩
    refine ⟨(w,nudge a b g v * z,u),⟨mem_univ _,ok⟩,?_⟩
    refine Prod.ext ?_ rfl
    change ⁅k,w⁆ * (nudge a b g v * z) = nudge (⁅k,w⁆ * a) b g v * (⁅k,w⁆ * z)
    unfold nudge
    group

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! Penalizing the sum of the input displacements keeps every prefix close to the identity. The list of conjugators need only be a net at the current scale. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

def Defect (x : H) (ε : ℝ) : Prop :=
  0 < Rotor.step x.val ∧ Rotor.step x.val ≤ ε^2 ∧
  ∀ g : H, ∃ a b w : H, dist a 1 ≤ 2 * ε ∧ dist b 1 ≤ 2 * ε ∧ dist w g < ε ∧
    ∀ v : H, Speed.toll x.val ≤ Speed.toll (nudge a b w v * x).val + ε * Rotor.step v.val

def price (y : H) (ε : ℝ) (z : H × ℝ) := Speed.toll (z.1 * y⁻¹).val + ε * z.2

theorem target [CompactSpace H] (y : H) (ε : ℝ) (s : List H) :
    ∃ u : H, ∃ t : ℝ, (u,t) ∈ table s ∧
      IsMinOn (price y ε) (table s) (u,t) := by
  have co : Continuous (price y ε) := by
    unfold price
    apply Continuous.add
    · apply continuous_toll.comp
      exact continuous_subtype_val.comp (continuous_fst.mul continuous_const)
    exact continuous_const.mul continuous_snd
  obtain ⟨⟨u,t⟩,ok,least⟩ := (table_compact s).exists_isMinOn ⟨_,start s⟩ co.continuousOn
  exact ⟨u,t,ok,least⟩

theorem cancel_price {P Q z t t' : ℝ} (p : 0 < ε)
    (low : P + ε*t ≤ Q + ε*t') (bound : t' ≤ t + z) :
    P ≤ Q + ε*z := by
  linarith only [low,mul_le_mul_of_nonneg_left bound p.le]

theorem perturb {x y a b w : H} {s : List H}
    (least : IsMinOn (price y ε) (table s) (x,t)) (p : 0 < ε)
    (alt : ∀ v : H, ∃ u ≤ t + dist v 1, (nudge a b w v * x,u) ∈ table s)
    (v : H) : Speed.toll (x*y⁻¹).val ≤ Speed.toll (nudge a b w v * (x*y⁻¹)).val + ε * Rotor.step v.val := by
  obtain ⟨t',bound,entry⟩ := alt v
  have low := least entry
  simp only [mem_setOf_eq,price] at low
  rw [mul_assoc (nudge a b w v)] at low
  have ans := cancel_price p low bound
  exact ans

theorem minimize [CompactSpace H] (p : 0 < ε) (y : H) (bad : y.val ∉ ⁅H,H⁆)
    (tiny : Speed.toll y.val⁻¹ < ε^2) : ∃ x : H, Defect x ε := by
  obtain ⟨T,_,fin,cover⟩ := (isCompact_univ (X:=H)).finite_cover_balls p
  let s := fin.toFinset.toList
  obtain ⟨u,t,ok,least⟩ := target y ε s
  let x := u * y⁻¹
  have below : Speed.toll x.val + ε*t < ε^2 := by
    have test : price y ε (1,0) < ε^2 := by simpa only [price,one_mul,mul_zero,add_zero] using tiny
    exact (least (start s)).trans_lt test
  have pt := paid ok
  have ht : t ≤ ε := by
    apply (mul_le_mul_iff_right₀ p).mp
    rw [←sq]
    exact (le_add_of_nonneg_left (toll_nn x.val)).trans below.le
  refine ⟨x,?_,?_,?_⟩
  · refine (step_nn _).lt_of_ne ?_
    intro e
    have eq : u * y⁻¹ = 1 := Subtype.ext (Rotor.step_eq.mp e.symm)
    have same := mul_inv_eq_one.mp eq
    rw [←same] at bad
    exact bad (algebraic ok)
  · exact (toll_lo _).trans ((le_add_of_nonneg_right (mul_nonneg p.le pt)).trans below.le)
  intro g
  obtain ⟨w,hw,near⟩ := mem_iUnion₂.mp (cover (mem_univ g))
  have active : w ∈ s := Finset.mem_toList.mpr (fin.mem_toFinset.mpr hw)
  obtain ⟨a,b,ha,hb,adjusted⟩ := adjust ok active
  have d := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2 by norm_num)
  exact ⟨a,b,w,ha.trans d,hb.trans d,(dist_comm w g).trans_lt (mem_ball.mp near),
    perturb least p adjusted⟩

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! A moving conjugator contributes only its limit when conjugating an infinitesimal step. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

variable {ρ : ℕ → ℝ} {u v a b w : ℕ → H} {g : H}

theorem conjugate (h : Approach ρ (fun n => (u n).val) X)
    (lim : Tendsto w atTop (𝓝 g)) :
    Approach ρ (fun n => (w n * u n * (w n)⁻¹).val) (Speed.rotate g.val X) := by
  have l : Tendsto (fun n => (w n).val) atTop (𝓝 g.val) :=
    (continuous_subtype_val.tendsto _).comp lim
  have base := (l.mul h.base).mul l.inv
  rw [mul_one,mul_inv_cancel] at base
  have matrix_limit := ((matrix_isometry (K:=K)).continuous.tendsto _).comp l
  have inverse_limit := ((matrix_isometry (K:=K)).continuous.tendsto _).comp l.inv
  have dir := (matrix_limit.mul h.dir).mul inverse_limit
  exact ⟨base,dir.congr fun _ => (slope_conj _ _ _).symm⟩

theorem tiny_conjugate (h : Approach ρ (fun n => (u n).val) X)
    (lim : Tendsto w atTop (𝓝 1)) :
    Approach ρ (fun n => (w n * u n * (w n)⁻¹).val) X := by
  have e : Speed.rotate (1:Turn K) X = X := by
    rw [Speed.rotate,inv_one]
    change (1: Endo K) * X * 1 = X
    rw [one_mul,mul_one]
  exact e ▸ conjugate (H:=H) (u:=u) h lim

theorem half_move (h : Approach ρ (fun n => (u n).val) X)
    (k : Approach ρ (fun n => (v n).val) ((2:ℝ)⁻¹ • X))
    (la : Tendsto a atTop (𝓝 1)) (lb : Tendsto b atTop (𝓝 1)) (lw : Tendsto w atTop (𝓝 g)) :
    Approach ρ (fun n => (nudge (a n) (b n) (w n) (v n) * u n).val)
      ((2:ℝ)⁻¹ • (X + Speed.rotate g.val X)) := by
  have left := conjugate (u:=v) k lw
  have right := tiny_conjugate (u:=fun n => (v n)⁻¹) k.inverse lb
  have middle := tiny_conjugate
    (u:=fun n => (w n * v n * (w n)⁻¹) * (b n * (v n)⁻¹ * (b n)⁻¹))
    (left.mul right) la
  have result := middle.mul h
  have e : Speed.rotate g.val ((2:ℝ)⁻¹ • X) + -((2:ℝ)⁻¹ • X) + X =
      (2:ℝ)⁻¹ • (X + Speed.rotate g.val X) := by
    unfold Speed.rotate
    rw [scale_right,scale_left]
    module
  rw [e] at result
  exact result

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! After division by the residual displacement, the variation penalty vanishes. Strict convexity forces every limiting secant to commute with every conjugator. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

variable {e : ℕ → ℝ} {x : ℕ → H}

theorem Defect.small (h : ∀ n, Defect (x n) (e n)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => Rotor.step (x n).val) atTop (𝓝 0) :=
  squeeze_zero (fun _ => step_nn _) (fun n => (h n).2.1)
    (by simpa only [sq,zero_mul] using he.mul he)

theorem split (p : 0 < r) (pe : 0 ≤ ε) {u v w : Turn K}
    (small : Rotor.step w ≤ r)
    (le : Speed.toll u ≤ Speed.toll v + ε * Rotor.step w) :
    Speed.cost (Speed.slope r u) ≤ Speed.cost (Speed.slope r v) + ε := by
  rw [Speed.normalized p,Speed.normalized p,inv_mul_le_iff₀ p,mul_add,mul_inv_cancel_left₀ p.ne']
  exact le.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left small pe).trans_eq (mul_comm _ _)))

theorem fixed [CompactSpace H] (h : ∀ n, Defect (x n) (e n))
    (pe : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (lim : Tendsto (fun n => Rotor.direction (x n).val) atTop (𝓝 X))
    (unit : ‖X‖ = 1) (W : Turn K) (hw : W ∈ H) : Speed.rotate W X = X := by
  have pos (i : ℕ) := (h i).1
  have small := Defect.small h he
  have original : Approach (fun n => Rotor.step (x n).val) (fun n => (x n).val) X :=
    ⟨tendsto_iff_dist_tendsto_zero.mpr small,lim⟩
  have good := CompactTurn.reach (u:=x) pos small lim
  obtain ⟨v,near,k⟩ := half good unit pos small
  let g : H := ⟨W,hw⟩
  choose a b w ha hb hw comp using fun n => (h n).2.2 g
  have twice : Tendsto (fun n => 2*e n) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul 2
  have la := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ha twice)
  have lb := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hb twice)
  have lw := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hw n).le) he)
  have alt := half_move (u:=x) (v:=v) original k la lb lw
  have old := (continuous_cost.tendsto _).comp original.dir
  have new := ((continuous_cost.tendsto _).comp alt.dir).add he
  rw [add_zero] at new
  refine cost_rigid _ _ (le_of_tendsto_of_tendsto' old new ?_)
  exact fun i => split (pos i) (pe i).le (near i) (comp i (v i))

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! The rigid direction produces nonidentity central powers arbitrarily close to the identity. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

theorem obstruct [CompactSpace H] {e : ℕ → ℝ} {x : ℕ → H}
    (h : ∀ n, Defect (x n) (e n)) (pe : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ H, Center.central H V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  have pos (i : ℕ) := (h i).1
  have near := Defect.small h he
  have bound (i : ℕ) : Rotor.direction (x i).val ∈ closedBall (0:Endo K) 1 := by
    rw [mem_closedBall,dist_zero_right,direction_norm (pos i)]
  obtain ⟨X,_,a,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  let u := x ∘ a
  have dl : Tendsto (fun n => Rotor.direction (u n).val) atTop (𝓝 X) := lim
  have du (i : ℕ) : 0 < Rotor.step (u i).val := pos (a i)
  have unit : ‖X‖ = 1 := tendsto_nhds_unique dl.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (du i)).symm)
  have hold := fixed (x:=u) (e:=e ∘ a) (fun i => h (a i))
    (fun i => pe (a i)) (he.comp inc.tendsto_atTop) dl unit
  let j (i : ℕ) := Rotor.count t (u i).val
  obtain ⟨V,b,mono,conv⟩ := CompactSpace.tendsto_subseq (fun i => u i ^ j i)
  have vl : Tendsto (fun i => (u (b i)).val ^ j (b i)) atTop (𝓝 V.val) :=
    (continuous_subtype_val.tendsto _).comp conv
  have dt := (CompactTurn.times (u:=u) du (near.comp inc.tendsto_atTop) pt.le).comp
    mono.tendsto_atTop
  have dir := dl.comp mono.tendsto_atTop
  have central := central_power (u:=u ∘ b) (j:=j ∘ b) (fun i => du (b i)) dir hold dt vl
  refine ⟨V.val,V.property,central,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' ((continuous_step.tendsto _).comp vl) dt
      (fun i => step_pow _ _)
  intro eq
  rw [eq] at vl
  exact nonzero_power (u:=u ∘ b) (j:=j ∘ b) (fun i => du (b i)) dir unit pt lt dt vl

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! A discrete centre excludes arbitrarily small defects. Connectedness promotes the resulting neighborhood to the entire group. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

theorem around [CompactSpace H]
    (discrete : ∃ δ > (0:ℝ), ∀ V ∈ H, Center.central H V → dist V 1 < δ → V = 1) :
    ∃ δ > (0:ℝ), ∀ V ∈ H, dist V 1 < δ → V ∈ ⁅H,H⁆ := by
  by_contra! no
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have pe (n : ℕ) : 0 < e n := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have each (n : ℕ) : ∃ x : H, Defect x (e n) := by
    let C := 1 + Real.sqrt (Fintype.card K)
    obtain ⟨r,pr,hr⟩ := exists_pos_mul_lt (pow_pos (pe n) 2) C
    obtain ⟨v,hv,small,bad⟩ := no r pr
    refine minimize (pe n) ⟨v,hv⟩ bad ((toll_hi _).trans_lt ?_)
    have same : Rotor.step v⁻¹ = dist v 1 := by
      simpa only [inv_one] using CompactTurn.inverse v 1
    exact (mul_le_mul_of_nonneg_left (same.trans_lt small).le (show 0 ≤ C by unfold C; positivity)).trans_lt hr
  choose x hx using each
  obtain ⟨δ,pδ,rigid⟩ := discrete
  obtain ⟨t,pt,small⟩ := exists_between (lt_min pδ zero_lt_one)
  obtain ⟨V,hV,c,near,bad⟩ := obstruct hx pe he pt (lt_min_iff.mp small).2
  exact bad (rigid V hV c (near.trans_lt (lt_min_iff.mp small).1))

theorem perfect [CompactSpace H] (conn : IsPreconnected (H : Set (Turn K)))
    (discrete : ∃ δ > (0:ℝ), ∀ V ∈ H, Center.central H V → dist V 1 < δ → V = 1) :
    ⁅H,H⁆ = H := by
  obtain ⟨δ,pδ,near⟩ := around discrete
  apply le_antisymm (Subgroup.commutator_le_self _)
  intro v hv
  let P := fun x : Turn K => x ∈ ⁅H,H⁆
  have eq : P v = P 1 := by
    refine Center.local_global conn P pδ ?_ hv
    intro g hg small x _
    apply propext
    exact (Subgroup.mul_mem_cancel_right _ (near g hg small))
  exact eq.mpr (show P 1 from Subgroup.one_mem _)

end Derived
end CutOverlaps.Dictionary.MetricCode
end

/-! The subgroup in the similarity argument is the algebraic commutator subgroup of the identity component. No closure is necessary. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Derived
open Orbit Rotor Speed CompactTurn
open scoped commutatorElement
set_option maxHeartbeats 420000

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y : Endo K}
    {t r ε : ℝ}

theorem closed_perfect (G : Subgroup (Turn K)) :
    ⁅derived G,derived G⁆ = derived G := by
  letI : CompactSpace (derived G) :=
    isCompact_iff_compactSpace.mp (derived_closed _).isCompact
  exact perfect (derived_connected G) (Center.discrete G)

theorem exact_derived (G : Subgroup (Turn K)) [CompactSpace G] :
    derived G = ⁅component G,component G⁆ := by
  have within : derived G ≤ component G :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_self _)
      (compact_component G).isClosed
  exact le_antisymm ((closed_perfect G).ge.trans (Subgroup.commutator_mono within within))
    (Subgroup.le_topologicalClosure _)

theorem kernel_eq {A : Type*} (s : A → RatioMark K) :
    CompactTurn.kernel s = ⁅component (hull s),component (hull s)⁆ := by
  letI : CompactSpace (hull s) :=
    isCompact_iff_compactSpace.mp (Nearby.generated s).isClosed_topologicalClosure.isCompact
  exact exact_derived (hull s)

theorem actual (G : Subgroup (Turn K)) [CompactSpace G] :
    let H := ⁅component G,component G⁆
    CompactSpace H ∧ PreconnectedSpace H ∧
    (∀ W ∈ G, ∀ U ∈ H, W * U * W⁻¹ ∈ H) ∧
    ⁅H,H⁆ = H ∧
    ∃ δ > (0:ℝ), ∀ U ∈ H, Center.central H U → dist U 1 < δ → U = 1 := by
  rw [←exact_derived G]
  exact ⟨isCompact_iff_compactSpace.mp (derived_closed _).isCompact,
    isPreconnected_iff_preconnectedSpace.mp (derived_connected _),
    fun _ hw _ hu => Center.conj_mem hw hu,closed_perfect G,Center.discrete G⟩

end Derived
end CutOverlaps.Dictionary.MetricCode
end
