import CutOverlaps.PacketGainGuardTrial
import CutOverlaps.PlaceSelectShieldContext
import CutOverlaps.SegmentPropagation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Normal coordinates before applying the pressure argument.
The excluded case consists of fractional linear maps in the given
coordinate itself. There is no dimension or pressure hypothesis. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open History History.Sets AnalyticOverlaps.Field
variable {F : RealMultipliers.OpenFamily Ω φ}
    {K V : Set ℂ} {D : ℝ} {i : A} {q : ℂ}

def Fractions (Ω : Set ℂ) (φ : A → ℂ → ℂ) : Prop :=
  ∀ j, ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
    ∀ z ∈ Ω, c*z+d ≠ 0 ∧ φ j z = (a*z+b)/(c*z+d)

structure Setup (F : RealMultipliers.OpenFamily Ω φ) (K : Set ℂ) (D : ℝ)
    (I V : Set ℂ) (i : A) (q : ℂ) : Prop extends Nest F I V, LinearLetter Ω φ D i q where
  core : History.Sets.Core F K
  bounded : Bornology.IsBounded Ω
  zero : (0:ℂ) ∈ K
  axis : D = 1 → AxisDomain Ω K φ
  alternatives : D = 1 ∨ ¬ RealMultipliers.AllReal Ω φ
  nonprojective : ¬ Fractions Ω φ

namespace Setup
variable (p : Setup F K D I V i q)
include p

theorem sub : K ⊆ interior I := by
  intro z hz
  obtain ⟨j,x,hx,rfl⟩ := p.core.back z hz
  exact p.trap j (subset_closure (mem_image_of_mem _ (p.core.sub hx)))

theorem room : (0:ℂ) ∈ _root_.interior I := p.sub p.zero

theorem base : I ⊆ Ω := p.sys.inside.trans (interior_subset.trans p.inside)

end Setup

theorem from_normal [Fintype A] [Nonempty A] (p : Normal F K D I V i q) : Setup F K D I V i q := by
  refine ⟨p.toNest,p.toLinearLetter,p.core,p.bounded,p.zero,p.axis,?_,?_⟩
  · exact p.shape.imp And.left And.right
  intro h
  exact p.nonprojective ⟨id,analyticOnNhd_id,injOn_id _,h⟩

end CutOverlaps.Tandem
end

/-! On an invariant compactum, two separated co-Lipschitz branches
give a monic polynomial norm bound. At most half the roots need to
be followed into the next branch. This works for compact sets with
no interval and for roots counted with multiplicity. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable {T K : Set ℂ} {a b r : ℝ} {f g : ℂ → ℂ}
open AnalyticOverlaps.Field

structure Branch (T : Set ℂ) (a : ℝ) (f : ℂ → ℂ) : Prop where
  continuous : ContinuousOn f T
  stable : MapsTo f T T
  lower : LowerOn T f (2*a)

structure Fork (T : Set ℂ) (a : ℝ) : Prop where
  compact : IsCompact T
  live : T.Nonempty
  pos : 0 < a
  small : a ≤ 1
  split : ∃ f g, Branch T a f ∧ Branch T a g ∧
    ∀ x ∈ T, ∀ y ∈ T, 2*a ≤ ‖f x-g y‖

theorem Branch.nearest (h : Branch T a f) (hc : IsCompact T) (live : T.Nonempty)
    (z : ℂ) : ∃ w, ∀ x ∈ T, a * ‖x-w‖ ≤ ‖f x-z‖ := by
  obtain ⟨w,hw,least⟩ := hc.exists_isMinOn live
    (f := fun y => ‖f y-z‖) (h.continuous.sub continuousOn_const).norm
  refine ⟨w,?_⟩
  intro x hx
  have tri := norm_sub_le_norm_sub_add_norm_sub (f x) z (f w)
  rw [norm_sub_rev z (f w)] at tri
  have m : ‖f w-z‖ ≤ ‖f x-z‖ := least hx
  linarith only [tri,m,h.lower x hx w hw]

theorem Fork.select (h : Fork T a) (Z : Multiset ℂ) :
    ∃ (f : ℂ → ℂ) (U V : Multiset ℂ), Branch T a f ∧ Z = U+V ∧
      U.card ≤ V.card ∧ ∀ z ∈ V, ∀ x ∈ T, a ≤ ‖f x-z‖ := by
  obtain ⟨f,g,hf,hg,sep⟩ := h.split
  let close z := ∃ x ∈ T, ‖f x-z‖ < a
  let X := Z.filter close
  let Y := Z.filter (fun z => ¬ close z)
  have eq : Z = X+Y := (Multiset.filter_add_not close Z).symm
  rcases le_total X.card Y.card with le|le
  · refine ⟨f,X,Y,hf,eq,le,?_⟩
    intro z hz x hx
    exact le_of_not_gt fun lt => (Multiset.mem_filter.mp hz).2 ⟨x,hx,lt⟩
  refine ⟨g,Y,X,hg,eq.trans (add_comm _ _),le,?_⟩
  intro z hz y hy
  obtain ⟨x,hx,lt⟩ := (Multiset.mem_filter.mp hz).2
  have tri := norm_sub_le_norm_sub_add_norm_sub (f x) z (g y)
  rw [norm_sub_rev z (g y)] at tri
  linarith only [lt,tri,sep x hx y hy]

def value (Z : Multiset ℂ) (x : ℂ) := (Z.map fun z => ‖x-z‖).prod

theorem pull_near (p : 0 < a) (U : Multiset ℂ) (x : ℂ) (φ : ℂ → ℂ)
    (h : ∀ z ∈ U, a * ‖x-φ z‖ ≤ ‖f x-z‖) :
    a^U.card * value (U.map φ) x ≤ value U (f x) := by
  have le := Multiset.prod_map_le_prod_map₀ (fun z => a * ‖x-φ z‖)
    (fun z => ‖f x-z‖) (by intros; positivity) h
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate] at le
  unfold value
  rw [Multiset.map_map]
  exact le

theorem pull_far (p : 0 < a) (V : Multiset ℂ) (x : ℂ)
    (h : ∀ z ∈ V, a ≤ ‖x-z‖) : a^V.card ≤ value V x := by
  have le := Multiset.prod_map_le_prod_map₀ (fun _ => a)
    (fun z => ‖x-z‖) (fun _ _ => p.le) h
  rwa [Multiset.map_const',Multiset.prod_replicate] at le

end CutOverlaps.Tandem
end

/-! A strictly positive law is a mixture of the uniform law and
point masses. Conditioning on the choices of components preserves
the order and the length of every step. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}

structure Full [Fintype U] (q : U → ℝ) : Prop where
  positive : ∀ u, 0 < q u
  mass : ∑ u, q u = 1

structure Mix [Fintype U] (q : U → ℝ) where
  w : Option U → ℝ
  pos : 0 < w none
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  recover : ∀ u, q u = w none * flat u + w (some u)

variable [Fintype U] [Nonempty U] {q : U → ℝ}

theorem Full.mix (h : Full q) : Nonempty (Mix q) := by
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have low (u) : 0 ≤ q u - q a * flat u := by
    apply sub_nonneg.mpr
    have le : flat u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
    exact (mul_le_of_le_one_right (h.positive a).le le).trans (least u (Finset.mem_univ u))
  let w : Option U → ℝ
    | none => q a
    | some u => q u - q a * flat u
  refine ⟨⟨w,h.positive a,?_,?_,?_⟩⟩
  · rintro (_|u)
    · exact (h.positive a).le
    exact low u
  · rw [Fintype.sum_option]
    change q a + (∑ u, (q u - q a * flat u)) = 1
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,h.mass,flat_total,mul_one,add_sub_cancel]
  intro u
  exact (add_sub_cancel (q a * flat u) (q u)).symm

def run {J : Type} (t : J → Option U) (x : J → U) (i : J) : U := (t i).getD (x i)

def law {J : Type} [Fintype J] (f : U → ℝ) (x : J → U) : ℝ := ∏ i, f (x i)

omit [Nonempty U] in
theorem law_flat {J : Type} [Fintype J] [DecidableEq J] (x : J → U) :
    law flat x = flat x := by
  simp only [law,flat,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow,inv_pow]

variable [DecidableEq U]

theorem Mix.slot (a : Mix q) (y : U) :
    q y = ∑ t : Option U, ∑ x : U, if t.getD x = y then a.w t * flat x else 0 := by
  rw [Fintype.sum_option,a.recover]
  change _ = (∑ x : U, if x = y then a.w none * flat x else 0) +
    ∑ t : U, ∑ x : U, if t = y then a.w (some t) * flat x else 0
  rw [Finset.sum_ite_eq']
  simp [←Finset.mul_sum,flat_total]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem Mix.cylinder (a : Mix q) (y : J → U) :
    law q y = ∑ t : J → Option U, ∑ x : J → U,
      if run t x = y then law a.w t * flat x else 0 := by
  unfold law
  simp_rw [a.slot]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  have h : (∀ i, (t i).getD (x i) = y i) ↔ run t x = y := funext_iff.symm
  simp only [h,←law_flat x,law]

theorem Mix.event (a : Mix q) (E : (J → U) → Prop) :
    probability (law q) E = ∑ t : J → Option U, law a.w t * probability flat (E ∘ run t) := by
  unfold probability
  simp_rw [a.cylinder]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp [mul_ite]

end CutOverlaps.Tandem
end

/-! An affine coordinate for a family already containing a linear contraction must itself be affine. Subtract its value at zero and use uniqueness of the linearizer. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
open History History.Sets AnalyticOverlaps.Field
variable {F : RealMultipliers.OpenFamily Ω φ}
    {K V : Set ℂ} {D : ℝ} {i : A} {q : ℂ}

theorem Setup.nonlinear (p : Setup F K D I V i q) : ¬ AffineIn Ω φ := by
  rintro ⟨H,hol,inj,eq⟩
  have zero := p.core.sub p.zero
  have fix : φ i 0 = 0 := by rw [p.rule _ zero,mul_zero]
  have nz := RealMultipliers.no_critical F.op hol inj zero
  obtain ⟨a,b,lin⟩ := eq i
  have coeff : a = q := by
    have h : H ∘ (fun z => q*z) =ᶠ[𝓝 0] (fun z => a*H z+b) := by
      filter_upwards [F.op.mem_nhds zero] with z hz
      rw [Function.comp_apply,← p.rule _ hz,lin _ hz]
    have hd := (hol _ zero).differentiableAt.hasDerivAt
    have hd' : HasDerivAt H (deriv H 0) (q*0) := by rw [mul_zero]; exact hd
    have he := h.deriv_eq
    rw [(hd'.comp (0:ℂ) ((hasDerivAt_id' _).const_mul q)).deriv,
      ((hd.const_mul a).add_const b).deriv,mul_one,mul_comm (deriv H _)] at he
    exact mul_right_cancel₀ nz he.symm
  subst a
  let h (z : ℂ) := H z - H 0
  have rule (z : ℂ) (hz : z ∈ Ω) : h (φ i z) = q * h z := by
    have c := lin _ zero
    rw [fix] at c
    unfold h
    rw [lin _ hz]
    linear_combination -c
  have g : Linearizer Ω (φ i) id 0 q :=
    ⟨⟨F.op,analyticOnNhd_id,by intro z _; simp,injOn_id _⟩,zero,rfl,p.rule⟩
  have hc : AnalyticOnNhd ℂ h Ω := hol.sub analyticOnNhd_const
  have dc : deriv h 0 = deriv H 0 :=
    ((hol _ zero).differentiableAt.hasDerivAt.sub_const _).deriv
  have proportional (z : ℂ) (hz : z ∈ Ω) : H z = deriv H 0 * z + H 0 := by
    have toward := (open_regular F i).approaches F.op F.conn.isPreconnected
      (F.compact i) (F.letter i).inner (fun _ hz => subset_closure (mem_image_of_mem _ hz)) zero fix hz
    have e := g.proportional (deriv_id _) (F.letter i).maps (norm_pos_iff.mp p.pos)
      hc (sub_self _) rule hz toward
    rw [dc] at e
    exact sub_eq_iff_eq_add.mp e
  apply p.nonprojective
  intro j
  obtain ⟨a,b,letter⟩ := eq j
  have cnt : a ≠ 0 := by
    intro ha
    obtain ⟨w,hw⟩ := F.moves _ zero
    have y := (F.letter w).maps zero
    exact hw ((F.letter j).inj y zero (inj ((F.letter j).maps y) ((F.letter j).maps zero)
      (by rw [letter _ y,letter _ zero,ha,zero_mul,zero_mul])))
  refine ⟨a*deriv H 0,a*H 0+b-H 0,0,deriv H 0,?_,?_⟩
  · rw [mul_zero,sub_zero]
    exact mul_ne_zero (mul_ne_zero cnt nz) nz
  intro z hz
  rw [zero_mul,zero_add]
  refine ⟨nz,(eq_div_iff nz).mpr ?_⟩
  have e := letter z hz
  rw [proportional _ ((F.letter j).maps hz),proportional _ hz] at e
  linear_combination e

end CutOverlaps.Tandem
end

/-! In the compressed local dichotomy, keep the fractional linear conclusion in the original variable. The same trace argument therefore needs no hypothesis about conjugate families. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
open CutOverlaps.Tandem (Setup Fractions)
namespace CutOverlaps.History.Sets.Shield.AxisTools

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

theorem fractions (F : RealMultipliers.OpenFamily Ω φ)
    {b : ℝ} (nz : b ≠ 0) (eq : ∀ z ∈ Ω, AnalyticOverlaps.Field.word φ f z = (b:ℂ)*z)
    (zero : (0:ℂ) ∈ Ω) (room : I ∈ 𝓝 (0:ℂ))
    (proj : ∀ j, ProjectiveOn I (compress φ f j)) : Fractions Ω φ := by
  intro j
  obtain ⟨a,e,c,d,det,rule⟩ := proj j
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast nz
  have hd : (a:ℂ)*d-e*c ≠ 0 := by exact_mod_cast det
  have det' : (a:ℂ)*(b*d)-e*(b*c) ≠ 0 := by
    convert mul_ne_zero hn hd using 1
    ring
  refine ⟨a,e,b*c,b*d,det',?_⟩
  apply extend_fraction F.conn.isPreconnected zero (F.letter j).hol det'
  filter_upwards [room,F.op.mem_nhds zero] with z hz hΩ
  have val := (eq_div_iff (rule z hz).1).mp (rule z hz).2
  rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,eq _ ((F.letter j).maps hΩ)] at val
  linear_combination val

variable {i : A} {a : ℝ}

theorem in_coordinate {J : Set ℂ} {p q : ℕ → List A} {E : MapSeq} {l : ℕ}
    (F : RealMultipliers.OpenFamily Ω φ) (bounded : Bornology.IsBounded Ω)
    (lin : ∀ z ∈ Ω, φ i z = (a:ℂ)*z) (ha : 0 < |a|) (small : |a| < 1)
    (np : ¬ Fractions Ω φ) (u : IsOpen U) (zero : (0:ℂ) ∈ U) (sub : U ⊆ Ω)
    (letters : ∀ j, Branch U (φ j)) (family : CommonFamily U φ p q E J l)
    (op : IsOpen Δ) (inside : Δ ⊆ Ω) : AllTraces Δ φ := by
  obtain ⟨r,hr,room⟩ := Metric.isOpen_iff.mp u _ zero
  obtain ⟨f,b,nz,smallb,eq,into⟩ := small_word F bounded lin ha small hr
  have mid : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have localLetters (j : A) : Branch (ball 0 r) (compress φ f j) := by
    have h := branch_word letters (j::f)
    refine ⟨h.analytic.mono room,?_,fun _ hx => h.noncritical _ (room hx),
      fun _ hx => h.real _ (room hx)⟩
    intro z hz
    have y := (F.letter j).maps (sub (room hz))
    rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,eq _ y]
    exact into y
  have law : EqOn (compress φ f i) (fun z => ((b*a:ℝ):ℂ)*z) (ball 0 r) := by
    intro z hz
    have h := sub (room hz)
    rw [compress,AnalyticOverlaps.Field.word,Function.comp_apply,
      eq _ ((F.letter i).maps h),lin _ h,Complex.ofReal_mul,← mul_assoc]
  have hab : ‖b*a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left ha.le smallb).trans_lt small
  have all := (generated_dichotomy isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    mid localLetters i (mul_ne_zero nz (abs_pos.mp ha)) hab law).resolve_right
      (fun h => np (fractions F nz eq (sub zero) (ball_mem_nhds _ hr) h))
  have cut := captures_attainable (φ := φ) op
  have one : power 0 ∈ attainable Δ φ op := by
    have h := scale_words family u op nz ((into.mono_left inside).mono_right room) (fun _ hz => eq _ (inside hz)) []
    change (fun z : ℂ => inverseDerivative (AnalyticOverlaps.Field.word φ []) (b*z)) ∈ attainable Δ φ op at h
    simpa [inverseDerivative,AnalyticOverlaps.Field.word,power] using h
  have adm : Admissible (ball 0 r) (compress φ f) (scaled b (attainable Δ φ op)) := by
    refine ⟨scaled_lie nz ⟨one,cut.bracket_mem⟩,scaled_closed (into.mono_left inside) cut.closed,?_⟩
    intro w
    rw [compressed]
    exact scale_words family u op nz ((into.mono_left inside).mono_right room) (fun _ hz => eq _ (inside hz)) _
  exact scaled_full nz (G := attainable Δ φ op) (fun P => generated_le adm (all P))

end CutOverlaps.History.Sets.Shield.AxisTools
end

/-! Every normalized attractor contains arbitrarily small compact subsets at the origin carrying two separated co-Lipschitz branches. -/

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

theorem shrink (p : Setup F K D I V i q) (pos : 0 < r) :
    ∃ u : ℂ, 0 < ‖u‖ ∧ MapsTo (fun z => u * z) K (K ∩ closedBall 0 r) := by
  obtain ⟨B,_,sub⟩ := p.core.compact.isBounded.subset_closedBall_lt 0 0
  have tend : Tendsto (fun n : ℕ => ‖q‖^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.small).mul_const B
  obtain ⟨N,hN⟩ := (tend.eventually (gt_mem_nhds pos)).exists
  refine ⟨q^N,by rw [norm_pow]; exact pow_pos p.pos _,?_⟩
  intro z hz
  constructor
  · suffices ∀ n : ℕ, q^n * z ∈ K from this N
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      have hf := p.core.forward i ih
      rw [p.rule _ (p.core.sub ih),← mul_assoc,← pow_succ'] at hf
      exact hf
  rw [mem_closedBall,dist_zero_right,norm_mul,norm_pow]
  have h := mem_closedBall.mp (sub hz)
  rw [dist_zero_right] at h
  exact (mul_le_mul_of_nonneg_left h (pow_pos p.pos _).le).trans (le_of_lt hN)

theorem local_fork (p : Setup F K D I V i q) (pos : 0 < r) :
    ∃ T ⊆ K, T ⊆ closedBall 0 r ∧ ∃ a, Fork T a := by
  obtain ⟨j,move⟩ := F.moves 0 (p.core.sub p.zero)
  let l := ‖φ j 0‖ / 2
  have pl : 0 < l := half_pos (norm_pos_iff.mpr move)
  let R := min r (l/2)
  let T := K ∩ closedBall (0:ℂ) R
  obtain ⟨u,pu,hu⟩ := shrink p (lt_min pos (half_pos pl))
  have ksub : K ⊆ V := p.sub.trans (interior_subset.trans p.sys.sub)
  have sub : T ⊆ K := inter_subset_left
  have live : T.Nonempty := ⟨0,p.zero,mem_closedBall_self (lt_min pos (half_pos pl)).le⟩
  have inside := sub.trans p.core.sub
  have emb := F.letter j
  have comp : IsCompact T := p.core.compact.inter_right isClosed_closedBall
  obtain ⟨w,pw,lo⟩ := compact_lower comp live (emb.hol.mono inside)
    (emb.inj.mono inside) (fun x hx => F.regular j _ (inside hx))
  have sep : ∀ x ∈ T, ∀ y ∈ T, l ≤ ‖x-φ j y‖ := by
    intro x hx y hy
    have a := dist_triangle (φ j 0) (φ j y) (0:ℂ)
    have b := dist_triangle (φ j y) x (0:ℂ)
    have c := p.sys.weak j (ksub p.zero) (ksub (sub hy))
    rw [dist_comm (φ j y) x,dist_eq_norm x (φ j y)] at b
    rw [dist_comm (0:ℂ) y] at c
    rw [dist_zero_right (φ j 0)] at a
    unfold l
    linarith only [a,b,c,mem_closedBall.mp hx.2,mem_closedBall.mp hy.2,
      show R ≤ ‖φ j 0‖ / 2 / 2 from min_le_right _ _]
  let t := min 1 (min ‖u‖ (min (‖u‖*w) (‖u‖*l)))
  have pt : 0 < t := by unfold t; positivity
  have ht : t ≤ 1 := min_le_left _ _
  have h := le_min_iff.mp (show t ≤ min ‖u‖ (min (‖u‖*w) (‖u‖*l)) from min_le_right _ _)
  refine ⟨T,sub,inter_subset_right.trans (closedBall_subset_closedBall (min_le_left _ _)),t/2,
    comp,live,half_pos pt,by linarith only [ht],(fun z => u*z),(fun z => u*φ j z),?_,?_,?_⟩
  · refine ⟨(continuous_const.mul continuous_id).continuousOn,
      fun _ hz => hu (sub hz),?_⟩
    intro x _ y _
    rw [← mul_sub,norm_mul,two_mul (t/2),add_halves]
    exact mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
  · refine ⟨continuousOn_const.mul (emb.hol.continuousOn.mono inside),
      fun _ hz => hu (p.core.forward j (sub hz)),?_⟩
    intro x hx y hy
    rw [← mul_sub,norm_mul,two_mul (t/2),add_halves]
    refine (mul_le_mul_of_nonneg_right (le_min_iff.mp h.2).1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lo x hx y hy) pu.le
  intro x hx y hy
  rw [← mul_sub,norm_mul,two_mul (t/2),add_halves]
  exact (le_min_iff.mp h.2).2.trans (mul_le_mul_of_nonneg_left (sep x hx y hy) pu.le)

end CutOverlaps.Tandem
end

/-! Pull back only the roots close to the selected branch. The number of such roots halves at every step, giving a linear total precision cost. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable {T K : Set ℂ} {a b r : ℝ} {f g : ℂ → ℂ}
open AnalyticOverlaps.Field

theorem Fork.points (h : Fork T a) (Z : Multiset ℂ) :
    ∃ x ∈ T, a^(2*Z.card) ≤ value Z x := by
  suffices ∀ n : ℕ, ∀ Z : Multiset ℂ, Z.card = n →
    ∃ x ∈ T, a^(2*Z.card) ≤ value Z x from this Z.card Z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z card
    by_cases zero : n = 0
    · have eq := Multiset.card_eq_zero.mp (card.trans zero)
      subst Z
      obtain ⟨x,hx⟩ := h.live
      exact ⟨x,hx,by simp [value]⟩
    obtain ⟨f,U,V,hf,rfl,le,far⟩ := h.select Z
    rw [Multiset.card_add] at card
    choose φ hφ using hf.nearest h.compact h.live
    obtain ⟨x,hx,large⟩ := ih U.card (by omega) (U.map φ) (Multiset.card_map _ _)
    rw [Multiset.card_map] at large
    have hi : a^(U.card+2*U.card) ≤ value U (f x) := by
      rw [pow_add]
      exact (mul_le_mul_of_nonneg_left large (pow_pos h.pos _).le).trans
        (pull_near (f:=f) h.pos U x φ (fun z _ => hφ z x hx))
    have lo := pull_far h.pos V (f x) (fun z hz => far z hz x hx)
    refine ⟨f x,hf.stable hx,?_⟩
    have prod := mul_le_mul hi lo (pow_pos h.pos _).le ((pow_pos h.pos _).le.trans hi)
    rw [← pow_add] at prod
    rw [Multiset.card_add,value,Multiset.map_add,Multiset.prod_add]
    exact (pow_le_pow_of_le_one h.pos.le h.small
      (show U.card+2*U.card+V.card ≤ 2*(U.card+V.card) by omega)).trans prod

theorem Fork.sample (h : Fork T a) {p : Polynomial ℂ} (monic : p.Monic) :
    ∃ x ∈ T, 1 ≤ Segment.cost (a^2) ^ (p.natDegree + 1) * ‖p.eval x‖ := by
  obtain ⟨x,hx,large⟩ := h.points p.roots
  have split := IsAlgClosed.splits p
  have eq : ‖p.eval x‖ = value p.roots x := by
    rw [split.eval_eq_prod_roots_of_monic monic]
    change normHom ((p.roots.map fun z => x-z).prod) = _
    rw [map_multiset_prod,Multiset.map_map]
    rfl
  have ha := pow_pos h.pos 2
  have one := Segment.cost_ge ha (pow_le_one₀ h.pos.le h.small)
  have mul : 1 ≤ Segment.cost (a^2) * a^2 := by
    rw [Segment.cost,mul_right_comm,div_mul_cancel₀ _ ha.ne']
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num))
  have lower := one_le_pow₀ (n:=p.natDegree) mul
  rw [mul_pow,← pow_mul] at lower
  refine ⟨x,hx,lower.trans ?_⟩
  rw [eq,split.natDegree_eq_card_roots]
  exact mul_le_mul (pow_le_pow_right₀ one (Nat.le_succ _)) large (pow_pos h.pos _).le
    (pow_nonneg (zero_le_one.trans one) _)

end CutOverlaps.Tandem
end

/-! Average the uniform estimate over the independently fixed steps.
A selected position contributes to the exponent exactly when its
mixture component is uniform. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable [Fintype U] {q : U → ℝ}

def live {J : Type} (S : Finset J) (t : J → Option U) := S.filter (fun i => t i = none)

def discount (r : ℝ) (x : Option U) : ℝ := if x = none then r else 1

namespace Mix

variable (a : Mix q)

def factor (r : ℝ) : ℝ := ∑ x, a.w x * discount r x

theorem factor_pos {r : ℝ} (pr : 0 < r) : 0 < a.factor r := by
  apply Finset.sum_pos'
  · intro i _
    apply mul_nonneg (a.nn i)
    unfold discount
    split
    · exact pr.le
    norm_num
  exact ⟨none,Finset.mem_univ _,by simpa [discount] using mul_pos a.pos pr⟩

theorem factor_small {r : ℝ} (hr : r < 1) : a.factor r < 1 := by
  refine lt_of_lt_of_eq ?_ a.mass
  apply Finset.sum_lt_sum
  · intro i _
    apply mul_le_of_le_one_right (a.nn i)
    unfold discount
    split
    · exact hr.le
    exact le_rfl
  exact ⟨none,Finset.mem_univ _,by simpa [discount] using mul_lt_of_lt_one_right a.pos hr⟩

variable {J : Type} [Fintype J] [DecidableEq J]

theorem average (S : Finset J) (r : ℝ) :
    ∑ t : J → Option U, law a.w t * r^(live S t).card = a.factor r ^ S.card := by
  let price := fun (j : J) (t : Option U) => if j ∈ S then discount r t else 1
  have mass (j : J) :
      ∑ i, a.w i * price j i = if j ∈ S then a.factor r else 1 := by
    by_cases hj : j ∈ S
    · simp only [price,if_pos hj,factor]
    simp only [price,if_neg hj,mul_one,a.mass]
  have value (t : J → Option U) : ∏ j, price j (t j) = r^(live S t).card := by
    simp only [price,←Finset.prod_filter]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp only [discount,←Finset.prod_filter,Finset.prod_const,live]
  calc
    _ = ∑ t : J → Option U, ∏ j, (a.w (t j) * price j (t j)) := by
      simp only [law,Finset.prod_mul_distrib,value]
    _ = ∏ j, ∑ i, a.w i * price j i := by
      exact (Fintype.prod_sum (κ := fun _ : J => Option U) (fun j i => a.w i * price j i)).symm
    _ = _ := by
      simp only [mass,←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        Finset.prod_const]

def base (c : ℝ) := Real.exp (-c/2)

def rate (c : ℝ) := -Real.log (a.factor (base c)) / Real.log 2

theorem rate_pos (pc : 0 < c) : 0 < a.rate c := by
  have lp : 0 < base c := Real.exp_pos _
  have ls : base c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (neg_pos.mpr (Real.log_neg (a.factor_pos lp) (a.factor_small ls)))
    (Real.log_pos (by norm_num))

theorem geometric (s : ℕ) (c : ℝ) :
    a.factor (base c) ^ s = (2:ℝ)^(-(a.rate c*s)) := by
  have p : 0 < a.factor (base c) := a.factor_pos (Real.exp_pos _)
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos p,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  unfold rate
  have le : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp

variable [Nonempty U] [DecidableEq U]

theorem combine (S : Finset J) (E : (J → U) → Prop)
    (h : ∀ t : J → Option U,
      probability flat (E ∘ run t) ≤ Real.exp (-((live S t).card * c) / 2)) :
    probability (law q) E ≤ (2:ℝ)^(-(a.rate c * S.card)) := by
  rw [a.event,← a.geometric,← a.average]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => a.nn _))
  apply (h t).trans_eq
  unfold base
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end Mix

end CutOverlaps.Tandem
end

/-! Recover the invariant real patch and the original word family using only the normalized geometry. This includes a disconnected real section. -/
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

omit [Fintype A] in
theorem axis_patch (one : D = 1) :
    ∃ U : Set ℂ, IsOpen U ∧ (0:ℂ) ∈ U ∧ U ⊆ I ∧ ∀ j, Branch U (φ j) := by
  obtain ⟨E,op,axis,_,_,stable⟩ := p.axis one
  have openSet := isOpen_interior (s := I) |>.inter (op.preimage Complex.continuous_re)
  have sub : K ⊆ interior I ∩ Complex.re ⁻¹' E := by
    refine subset_inter p.sub ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := axis hz
    exact hx
  obtain ⟨r,hr,room⟩ := p.core.compact.exists_cthickening_subset_open openSet sub
  have close := (thickening_subset_cthickening r K).trans room
  have small : thickening r K ⊆ I := close.trans (inter_subset_left.trans interior_subset)
  have wide := small.trans p.base
  refine ⟨thickening r K,isOpen_thickening,self_subset_thickening hr _ p.zero,small,?_⟩
  intro j
  refine ⟨(F.letter j).hol.mono wide,?_,fun _ hx => F.regular j _ (wide hx),?_⟩
  · intro z hz
    obtain ⟨y,hy,h⟩ := mem_thickening_iff.mp hz
    have hit := p.sys.weak j (p.sys.sub (small hz)) (p.sys.sub (interior_subset (p.sub hy)))
    exact mem_thickening_iff.mpr ⟨φ j y,p.core.forward j hy,hit.trans_lt h⟩
  intro x hx
  obtain ⟨y,_,hy⟩ := stable j (mem_image_of_mem Complex.ofReal (show x ∈ E from (close hx).2))
  rw [←hy,Complex.ofReal_im]

theorem traces (one : D = 1) (fail : ¬ ExponentialLower φ I)
    (op : IsOpen Δ) (inside : Δ ⊆ Ω) : AllTraces Δ φ := by
  obtain ⟨U,u,zero,sub,letters⟩ := axis_patch p one
  obtain ⟨r,hr,room⟩ := nhds_basis_closedBall.mem_iff.mp (u.mem_nhds zero)
  have inv (j) : MapsTo (φ j) I I := (p.sys.forward j).mono_left p.sys.sub
  obtain ⟨v,w,h⟩ := fast_of_no_lower p.compact.isBounded inv fail
  obtain ⟨κ,hκ,lower⟩ := uniform_lower p.compact p.conn.nonempty
    (fun j => (F.letter j).hol.mono p.base) (fun j => (F.letter j).inj.mono p.base)
    (fun j _ hx => F.regular j _ (p.base hx)) i
  have lo (j : A) : LowerOn U (φ j) κ :=
    fun _ hx _ hy => lower j _ (sub hx) _ (sub hy)
  have qr : (q.re:ℂ) = q := Complex.ext rfl (p.real one).symm
  have mag : ‖q‖ = |q.re| := by rw [← Real.norm_eq_abs,← Complex.norm_real,qr]
  have ha : 0 < |q.re| := mag ▸ p.pos
  have small : |q.re| < 1 := mag ▸ p.small
  have eq (z) (hz : z ∈ Ω) : φ i z = (q.re:ℂ)*z := by rw [qr,p.rule z hz]
  obtain ⟨j,hj⟩ := F.moves 0 (p.core.sub p.zero)
  obtain ⟨R,hR,bound⟩ := (p.compact.isBounded.subset sub).subset_closedBall_lt 0 (0:ℂ)
  have diff : ∀ᶠ n in atTop, ¬ (AnalyticOverlaps.Field.word φ (v n))
      =ᶠ[𝓝 0] (AnalyticOverlaps.Field.word φ (w n)) := by
    filter_upwards [h.distinct] with n hn germ
    exact hn (((Regular.words (open_regular F) (v n)).analytic.eqOn_of_preconnected_of_eventuallyEq
      (Regular.words (open_regular F) (w n)).analytic F.conn.isPreconnected
      (p.core.sub p.zero) germ).mono p.base)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp h.grows
  obtain ⟨_,_,_,_,_,family⟩ := axis_family u hR bound hr room letters hκ lo
    (fun _ hx => eq _ (p.base (sub hx))) ha small hj h.length diff lim (by
      filter_upwards [h.bound,h.geometric (show 0 < κ * (1/2) by positivity)] with n hn he z hz
      rw [Function.comp_apply,←mul_pow]
      exact (hn _ (sub (room hz))).trans he)
  exact in_coordinate F p.bounded eq ha small p.nonprojective u zero (sub.trans p.base)
    letters family op inside

end CutOverlaps.History.Sets.Shield.AxisTools
end

/-! Transfer the near-maximum for the bounded holomorphic family to the small compactum with two branches. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}
variable {T K : Set ℂ} {a b r : ℝ} {f g : ℂ → ℂ}
open AnalyticOverlaps.Field

open Components Phase Zeros
theorem Fork.peak (h : Fork T a) {V : Set ℂ} {R : ℝ} {L : ℕ}
    (pos : 0 < r) (small : 8*r ≤ 1)
    (room : closedBall (0:ℂ) (33*r) ⊆ V) (bounds : Bounded V f R)
    (positive : 0 < n) (peak : Peak f R r 0 n)
    (near : T ⊆ closedBall 0 r) (price : Segment.cost (a^2) ≤ (2:ℝ)^L) :
    ∃ t ∈ T, R ≤ (2:ℝ)^((2*L+5)*n) * ‖f t‖ := by
  obtain ⟨c,hc,rank⟩ := peak
  have sub : closedBall c (32*r) ⊆ V := by
    intro z hz
    apply room
    exact mem_closedBall.mpr ((dist_triangle _ c _).trans
      (by linarith only [mem_closedBall.mp hz,mem_closedBall.mp hc]))
  have live : f c ≠ 0 := by
    intro zero
    rw [zero,norm_zero,mul_zero] at rank
    exact bounds.pos.not_ge rank
  obtain ⟨p,monic,size,test⟩ := Segment.shield pos small (bounds.smooth.mono sub) live
    (fun y hy => (bounds.bound y (sub hy)).trans rank)
  obtain ⟨t,ht,lower⟩ := h.sample monic
  have close : t ∈ closedBall c (2*r) := by
    exact mem_closedBall.mpr ((dist_triangle _ 0 _).trans
      (by linarith only [mem_closedBall.mp (near ht),mem_closedBall.mp hc,dist_comm 0 c]))
  exact ⟨t,ht,Segment.polynomial_price positive size (pow_pos h.pos _)
    (pow_le_one₀ h.pos.le h.small) price (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    rank lower (test _ close)⟩

end CutOverlaps.Tandem
end

/-! The local information estimate is uniform over the actual
states used at each selected index. Freezing some coordinates leaves
the selected estimates at all the other indices unchanged. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {U : Type} {A : Type*} {φ : A → ℂ → ℂ} {I Ω Δ : Set ℂ}
    {δ ε c σ : ℝ} {k d m n M : ℕ}

open DistinctPressure.PacketGain

variable {J : Type} [LinearOrder J] [Fintype J] [Fintype U] [DecidableEq U]
    {B : U → ℂ → ℂ} {E : (J → U) → Prop} {j : J}

abbrev Mark (Ω I : Set ℂ) (B : U → ℂ → ℂ) (σ : ℝ) (M : ℕ)
    (E : (J → U) → Prop) (j : J) :=
  ∃ P Q k, Guarding.Marked (Equiv.refl (J → U)) Ω I B σ M E j P Q k

omit [Fintype J] [Fintype U] [DecidableEq U] in
theorem freeze (h : Mark Ω I B σ M E j) (t : J → Option U) (hj : t j = none) :
    Mark Ω I B σ M (E ∘ run t) j := by
  obtain ⟨P,Q,k,m⟩ := h
  refine ⟨P ∘ run t,Q ∘ run t,k,m.pos,fun _ hi => m.pre _ hi,fun _ hi => m.post _ hi,
    ?_,?_,?_,fun _ hi => m.move _ hi⟩
  · intro i hi a ha past
    apply m.know _ hi _ ha
    intro b hb
    exact congrArg (fun x => (t b).getD x) (past b hb)
  · intro i hi a ha future
    apply m.identify _ hi _ ha
    intro b hb
    exact congrArg (fun x => (t b).getD x) (future b hb)
  intro i hi
  have eq : run t i j = i j := by simp [run,hj]
  simpa only [Equiv.refl_apply,eq,Function.comp_apply] using m.step (run t i) hi

variable [Nonempty U] {q : U → ℝ}

theorem independent_markers (fee : Charge Ω I B σ M c)
    (a : Mix q) (S : Finset J) (h : ∀ j ∈ S, Mark Ω I B σ M E j) :
    probability (law q) E ≤ (2:ℝ)^(-(a.rate c * S.card)) := by
  apply a.combine S
  intro t
  apply Guarding.suppress (Equiv.refl _) (Classical.arbitrary U) fee
  intro j hj
  obtain ⟨mem,uniform⟩ := Finset.mem_filter.mp hj
  exact freeze (h j mem) t uniform

end CutOverlaps.Tandem
end
