import CutOverlaps.RotationReverse

/-! Full affine span is needed only modulo the kernel V.
The parameter space consists of a translation and a bounded
linear map on the original Euclidean space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

abbrev Form (K : Type*) [Fintype K] :=
  Space K × (Space K →L[ℝ] Space K)

def apply (u : Form K) (x : Space K) := u.1 + u.2 x

def full (V : Plane K) (Y : Path A → Space K) :=
  V ⊔ Submodule.span ℝ (Set.range fun p : Path A × Path A => Y p.1 - Y p.2) = ⊤

def silent (V : Plane K) (u : Form K) := ∀ x ∈ V, u.2 x = 0

theorem silent_closed (V : Plane K) : IsClosed {u | silent V u} := by
  have eq : {u | silent V u} =
      ⋂ x ∈ V, {u : Form K | u.2 x = 0} := by
    ext u
    simp only [mem_setOf_eq,silent,mem_iInter]
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_snd.clm_apply continuous_const) continuous_const

theorem test_continuous :
    Continuous (fun z : Form K × Space K => ‖apply z.1 z.2‖) :=
  (continuous_fst.fst.add (continuous_fst.snd.clm_apply continuous_snd)).norm

theorem full.visible [Nonempty A] {Y : Path A → Space K}
    (span : full V Y) {u : Form K} (kill : silent V u) (nz : u ≠ 0) :
    ∃ x, 0 < ‖apply u (Y x)‖ := by
  by_contra! no
  have eq (x) : u.1 + u.2 (Y x) = 0 :=
    norm_eq_zero.mp (le_antisymm (no x) (norm_nonneg _))
  have vanishes : (⊤ : Plane K) ≤ LinearMap.ker u.2.toLinearMap := by
    rw [← span]
    refine sup_le (fun x hx => kill x hx) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change u.2 (Y x - Y y) = 0
    rw [map_sub,sub_eq_zero]
    exact add_left_cancel ((eq x).trans (eq y).symm)
  have zero (z : Space K) : u.2 z = 0 := vanishes (Submodule.mem_top (R := ℝ) (x := z))
  apply nz
  refine Prod.ext ?_ (ContinuousLinearMap.ext zero)
  have h := eq (Classical.arbitrary (Path A))
  rwa [zero,add_zero] at h

theorem full.of_span {Y : Path A → Space K}
    (sub : Lᗮ ≤ V)
    (span : L ≤ Submodule.span ℝ (Set.range fun p : Path A × Path A => Y p.1 - Y p.2)) :
    full V Y := by
  unfold full
  have e : (Lᗮ : Plane K) ⊔ L = ⊤ := by rw [sup_comm,Submodule.sup_orthogonal_of_hasOrthogonalProjection]
  exact top_unique (e.symm.le.trans (sup_le_sup sub span))


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! A nonzero test visible at one address is uniformly visible
on a positive cylinder and for every nearby affine test. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def uniform (S : Set (Form K)) :=
  ∃ a : ℝ, 0 < a ∧ ∀ u ∈ S,
    ∃ E : Set (Path A), a ≤ p.law.real E ∧
      ∀ x ∈ E, a ≤ ‖apply u (Natural.code r norm x)‖

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cylinder_inside (x : Path A) {U : Set (Space K)}
    (h : U ∈ 𝓝 (Natural.code r norm x)) :
    ∃ n : ℕ, ∀ y ∈ cylinder 0 (block 0 n x), Natural.code r norm y ∈ U := by
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨n,small⟩ := ((Ball.periods_zero.comp (Natural.grows r x)).eventually_lt_const
    (half_pos ha)).exists
  refine ⟨n,?_⟩
  intro y hy
  have eq : block 0 n y = block 0 n x := hy
  have l : Natural.L s n y = Natural.L s n x := by
    rw [Natural.L,Natural.L,multiply_depends s _ eq]
  have other := Natural.error r norm y n
  rw [Natural.same_translation eq,l] at other
  apply sub
  rw [Metric.mem_ball]
  have t := dist_triangle_right (Natural.code r norm y) (Natural.code r norm x)
    (Natural.B s c n x)
  change period (Natural.L s n x) < a/2 at small
  linarith only [small,t,other,Natural.error r norm x n]

omit [Nonempty A] in
theorem visible_neighborhood (hp : p.Positive) {u : Form K}
    (seen : ∃ x, 0 < ‖apply u (Natural.code r norm x)‖) :
    ∃ S ∈ 𝓝 u, uniform r norm p S := by
  obtain ⟨x,h⟩ := seen
  let a := ‖apply u (Natural.code r norm x)‖ / 2
  have around : ∀ᶠ z : Form K × Space K in 𝓝 (u,Natural.code r norm x),
      a < ‖apply z.1 z.2‖ :=
    test_continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self h))
  rw [nhds_prod_eq] at around
  obtain ⟨S,hs,U,hu,sub⟩ := Filter.mem_prod_iff.mp around
  obtain ⟨n,inside⟩ := cylinder_inside r norm x hu
  let E := cylinder 0 (block 0 n x)
  have pos : 0 < p.law.real E := p.cylinder_pos hp _
  refine ⟨S,hs,min a (p.law.real E),lt_min (half_pos h) pos,?_⟩
  intro z hz
  refine ⟨E,min_le_right _ _,?_⟩
  exact fun y hy => (min_le_left _ _).trans (show a < ‖apply z (Natural.code r norm y)‖
    from sub (a := (z,Natural.code r norm y)) ⟨hz,inside _ hy⟩).le


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Compactness only enters after restricting to a fixed-size
annulus of affine tests that vanish linearly on the kernel. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def box (V : Plane K) (C : ℝ) :=
  {u : Form K | 1/8 ≤ ‖u‖ ∧ ‖u‖ ≤ C ∧ silent V u}

theorem compact_box (V : Plane K) (C : ℝ) : IsCompact (box V C) := by
  have a : IsClosed {u : Form K | 1/8 ≤ ‖u‖} :=
    isClosed_le continuous_const continuous_norm
  have b := ((isCompact_closedBall (0 : Form K) C).inter_right a).inter_right (silent_closed V)
  have e : box V C = Metric.closedBall (0 : Form K) C ∩
      {u | 1/8 ≤ ‖u‖} ∩ {u | silent V u} := by
    ext u
    simp only [box,mem_setOf_eq,mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    tauto
  exact e.symm ▸ b

theorem probe (hp : p.Positive) (span : full V (Natural.code r norm)) (C : ℝ) :
    uniform r norm p (box V C) := by
  refine (compact_box V C).induction_on (p := uniform r norm p) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ h => (Set.notMem_empty _ h).elim⟩
  · rintro _ _ sub ⟨a,pa,cyl⟩
    exact ⟨a,pa,fun z hz => cyl z (sub hz)⟩
  · rintro _ _ ⟨a,pa,ca⟩ ⟨b,pb,cb⟩
    refine ⟨min a b,lt_min pa pb,?_⟩
    rintro z (hz|hz)
    · obtain ⟨E,h,seen⟩ := ca z hz
      exact ⟨E,(min_le_left _ _).trans h,fun x hx => (min_le_left _ _).trans (seen x hx)⟩
    obtain ⟨E,h,seen⟩ := cb z hz
    exact ⟨E,(min_le_right _ _).trans h,fun x hx => (min_le_right _ _).trans (seen x hx)⟩
  intro u h
  have nz : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)
  obtain ⟨S,around,works⟩ := visible_neighborhood r norm p hp (span.visible h.2.2 nz)
  exact ⟨S,mem_nhdsWithin_of_mem_nhds around,works⟩


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Convert coordinate boxes into bounds for the Euclidean
norm and the operator norm. This also works in dimension zero. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

def size (K : Type*) [Fintype K] := (Fintype.card K + 2:ℝ) * extent K + 1

theorem size_pos (K : Type*) [Fintype K] : 0 < size K := by
  unfold size extent
  positivity

theorem norm_coords {x : Space K} {a : ℝ} (nn : 0 ≤ a) (h : ∀ i, |x i| ≤ a) :
    ‖x‖ ≤ extent K * a := by
  have pos : 0 ≤ extent K * a := by unfold extent; positivity
  apply (sq_le_sq₀ (norm_nonneg _) pos).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,extent,Real.sq_sqrt (Nat.cast_nonneg _)]
  have each (i) : ‖x i‖^2 ≤ a^2 := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) nn).mpr (h i)
  exact (Finset.sum_le_sum fun i _ => each i).trans_eq (by simp)

theorem norm_columns {T : Space K →L[ℝ] Space K}
    (h : ∀ i j : K, |T (EuclideanSpace.single j 1) i| ≤ 1) :
    ‖T‖ ≤ (Fintype.card K : ℝ) * extent K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold extent; positivity)
  intro x
  let b := EuclideanSpace.basisFun K ℝ
  have each (j : K) : ‖b.repr x j • T (b j)‖ ≤ ‖x‖ * extent K := by
    rw [norm_smul]
    apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
    · exact (PiLp.norm_apply_le (b.repr x) j).trans_eq (b.repr.norm_map _)
    unfold b
    rw [EuclideanSpace.basisFun_apply]
    exact (norm_coords zero_le_one (fun i => h i j)).trans_eq (mul_one _)
  have sum := norm_sum_le (Finset.univ : Finset K) (fun j => b.repr x j • T (b j))
  have rep : T x = ∑ j, b.repr x j • T (b j) := by
    simpa only [map_sum,map_smul] using congrArg T (b.sum_repr x).symm
  rw [rep]
  refine sum.trans ((Finset.sum_le_sum fun j _ => each j).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem affine_norm {u : Form K}
    (translation : ∀ i, |u.1 i| ≤ 2) (turn : ∀ i j : K, |u.2 (EuclideanSpace.single j 1) i| ≤ 1) :
    ‖u‖ ≤ size K := by
  have a := norm_coords (by norm_num : (0:ℝ) ≤ 2) translation
  have b := norm_columns turn
  have e : 0 ≤ extent K := by unfold extent; positivity
  have d : 0 ≤ (Fintype.card K : ℝ) * extent K := mul_nonneg (Nat.cast_nonneg _) e
  rw [Prod.norm_def,size]
  exact max_le (by linarith only [a,d]) (by linarith only [b,e])


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The projected affine discrepancy at mesh j is a concrete
bounded linear test on the continuation, plus a translation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

def spin (V : Plane K) (q : RatioMark K) : Space K →L[ℝ] Space K :=
  (perpendicular V).comp q.unitaryPart.toLinearIsometry.toContinuousLinearMap

theorem spin_apply (V : Plane K) (q : RatioMark K) (z : Space K) :
    spin V q z = perpendicular V (q.unitaryPart z) := rfl

theorem rotate (v : invariant s V) (n : ℕ) (x : Path A) (z : Space K) :
    spin V (multiply s n x) z = (multiply s n x).unitaryPart (perpendicular V z) := by
  induction n generalizing z with
  | zero =>
    change perpendicular V ((1 : RatioMark K).unitaryPart z) =
      (1 : RatioMark K).unitaryPart (perpendicular V z)
    rw [unitary_id,unitary_id]
  | succ n ih =>
    rw [multiply,spin_apply,compose_unitary,compose_unitary]
    rw [←spin_apply,ih,rotate_plane _ _ (v _)]

def drift (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n : ℕ) (x : Path A) :=
  perpendicular V (Record.displacement s c n x)

def test (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n j : ℕ) (x y : Path A) : Form K :=
  ((4:ℝ)^j • (drift s c V n x - drift s c V n y),
   (4:ℝ)^j • (spin V (multiply s n x) - spin V (multiply s n y)))

variable {n j : ℕ} {x y : Path A}

theorem silent_test (v : invariant s V) : silent V (test s c V n j x y) := by
  intro z hz
  simp only [test,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,rotate v,
    kills _ hz,map_zero,sub_zero,smul_zero]

theorem linear_test (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n j : ℕ) (x y : Path A) (z : Space K) :
    (test s c V n j x y).2 z =
      (4:ℝ)^j • (spin V (multiply s n x) z - spin V (multiply s n y) z) := rfl

theorem test_value (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n j : ℕ) (x y : Path A) (z : Space K) :
    apply (test s c V n j x y) z =
      (4:ℝ)^j • ((drift s c V n x + spin V (multiply s n x) z) -
        (drift s c V n y + spin V (multiply s n y) z)) := by
  rw [apply,linear_test,add_sub_add_comm,smul_add]
  rfl


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The initial record fixes the scalar and every projected
unitary column on the fixed component. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable {n j : ℕ} {x y : Path A}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {Z : Cells (Path A)}

theorem common_ratio (h : y ∈ (Record.common s F Z n).atPoint x) :
    (multiply s n y).ratio = (multiply s n x).ratio := by
  have tag := h.2.1
  rw [Similarity.counts_at] at tag
  have e : Similarity.tally n y = Similarity.tally n x := tag
  let f := fun a => (s a).ratio
  rw [RatioMark.ratio_word,RatioMark.ratio_word,Similarity.scalars f,
    Similarity.scalars f,e]

theorem fixed_spin (f : invariant s F) (h : y ∈ (Record.common s F Z n).atPoint x)
    (z : Space K) : spin F (multiply s n y) z = spin F (multiply s n x) z := by
  have a : multiply (Record.axis s F) n y = multiply (Record.axis s F) n x :=
    (product_eq _ n x y).mp h.2.2
  have eq : perpendicular F (multiply (RatioMark.linear s) n y z) =
      perpendicular F (multiply (RatioMark.linear s) n x z) := by
    rw [←Record.axis_action f,←Record.axis_action f,a]
  rw [←RatioMark.act_word,←RatioMark.act_word,RatioMark.act_unitary,
    RatioMark.act_unitary,map_smul,map_smul,common_ratio h] at eq
  exact (smul_right_injective _ (multiply s n x).pos.ne') eq

theorem entry_column (f : invariant s F) (h : y ∈ (Record.common s F Z n).atPoint x)
    (i t : K) :
    Levels.entry s c (Record.moving V F) n x i (some t) -
      Levels.entry s c (Record.moving V F) n y i (some t) =
      (spin V (multiply s n x) (EuclideanSpace.single t 1) -
       spin V (multiply s n y) (EuclideanSpace.single t 1)) i := by
  let e : Space K := EuclideanSpace.single t 1
  change (spin V (multiply s n x) e i - spin F (multiply s n x) e i) -
    (spin V (multiply s n y) e i - spin F (multiply s n y) e i) = _
  rw [fixed_spin f h,sub_sub_sub_cancel_right]
  rfl


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! A pair in a mesh annulus gives one test in the fixed
annulus from the uniform compactness lemma. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable {n j : ℕ} {x y : Path A}

def near (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (n j : ℕ) :=
  Weave.close (Mesh.readings s c (Record.moving V F) n) (Record.fixed s c F n) j

omit [Fintype K] in
theorem scaled_abs (k : ℕ) (z : Space K) (i : K) :
    |((4:ℝ)^k • z) i| = 4^k * |z i| := by
  rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^k)]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {Z : Cells (Path A)}

theorem upper (f : invariant s F) (h : y ∈ (Record.common s F Z n).atPoint x)
    (close : near s c V F n j x y) : ‖test s c V n j x y‖ ≤ size K := by
  apply affine_norm
  · intro i
    have m := close.1 (i,none)
    have d := close.2 i
    change (4:ℝ)^j * |(drift s c V n x i - Record.fixed s c F n i x) -
      (drift s c V n y i - Record.fixed s c F n i y)| ≤ 1 at m
    change |((4:ℝ)^j • (drift s c V n x - drift s c V n y)) i| ≤ 2
    rw [scaled_abs,PiLp.sub_apply]
    rw [sub_sub_sub_comm] at m
    let a := drift s c V n x i - drift s c V n y i
    let b := Record.fixed s c F n i x - Record.fixed s c F n i y
    have tri : |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
    have both := mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 4^j)
    change (4:ℝ)^j * |a| ≤ 2
    change (4:ℝ)^j * |a-b| ≤ 1 at m
    change (4:ℝ)^j * |b| ≤ 1 at d
    linarith only [both,m,d]
  intro i t
  rw [linear_test,scaled_abs,←entry_column (c := c) f h]
  exact close.1 (i,some t)

theorem lower (f : invariant s F) (sub : V ≤ F)
    (h : y ∈ (Record.common s F Z n).atPoint x)
    (far : ¬near s c V F n (j+1) x y) : 1/8 ≤ ‖test s c V n j x y‖ := by
  by_contra! bad
  apply far
  let u := test s c V n j x y
  have b₁ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have b₂ : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  have tr : 4^j * dist (drift s c V n x) (drift s c V n y) ≤ ‖u‖ := by
    rw [dist_eq_norm,←Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4^j),←norm_smul]
    exact b₁
  change ‖u‖ < 1/8 at bad
  constructor
  · rintro ⟨i,_|t⟩
    · have proj := Record.moving_bound sub (Record.displacement s c n x)
        (Record.displacement s c n y) i
      have step := mul_le_mul_of_nonneg_left proj (by positivity : (0:ℝ) ≤ 4^(j+1))
      refine step.trans ?_
      rw [pow_succ]
      unfold drift at tr
      linarith only [tr,bad]
    let e : Space K := EuclideanSpace.single t (1:ℝ)
    have bound := (PiLp.norm_apply_le (u.2 e) i).trans (u.2.le_opNorm e)
    have one : ‖e‖ = 1 := by simp [e]
    rw [one,mul_one,Real.norm_eq_abs] at bound
    unfold u at bound
    rw [linear_test,scaled_abs] at bound
    change (4:ℝ)^(j+1) * |Levels.entry s c (Record.moving V F) n x i (some t) -
      Levels.entry s c (Record.moving V F) n y i (some t)| ≤ 1
    rw [entry_column f h,pow_succ]
    unfold e at bound
    change (4:ℝ)^j * _ ≤ ‖u.2‖ at bound
    linarith only [bound,b₂,bad]
  intro i
  have proj := Record.projected_bound sub (Record.displacement s c n x)
    (Record.displacement s c n y) i
  refine (mul_le_mul_of_nonneg_left proj (by positivity : (0:ℝ) ≤ 4^(j+1))).trans ?_
  rw [pow_succ]
  unfold drift at tr
  linarith only [tr,bad]


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The geometric probe uses a finite suffix selected on its
actual duration. The same address works for all sufficiently
late truncations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)

theorem components {u : Form K} {C : ℝ} (h : u ∈ box V C) :
    ‖u.1‖ ≤ C ∧ ‖u.2‖ ≤ C :=
  max_le_iff.mp h.2.1

theorem radius {k : ℕ} {z : Path A} {H : ℕ}
    (large : H ≤ Reverse.front s z k) :
    dist (Natural.code r norm z) (Natural.B s c k z) ≤ period H := by
  apply (Natural.error r norm z k).trans
  apply Components.tolerance_anti
  exact Nat.cast_le.mpr (by rw [Natural.floor]; exact Nat.le_floor large)

include norm in
theorem truncation {u : Form K} {a : ℝ} {H : ℕ} (h : u ∈ box V (size K))
    (room : size K * period H < a/2) {z : Path A} (seen : a ≤ ‖apply u (Natural.code r norm z)‖)
    {k : ℕ} (large : H ≤ Reverse.front s z k) :
    ‖apply u (Natural.B s c k z)‖ ∈ Icc (a/2) (2*size K) := by
  let b := Natural.B s c k z
  let y := Natural.code r norm z
  have ⟨c₁,c₂⟩ := components h
  have err : ‖u.2 (y-b)‖ < a/2 := by
    refine (u.2.le_opNorm _).trans_lt (lt_of_le_of_lt ?_ room)
    rw [← dist_eq_norm]
    exact mul_le_mul c₂ (radius r norm large) dist_nonneg (size_pos K).le
  have eq : apply u y = apply u b + u.2 (y-b) := by
    rw [apply,apply,map_sub]
    abel
  change a ≤ ‖apply u y‖ at seen
  have unit : ‖b‖ ≤ 1 := Layout.unit s c norm _ _
  change ‖apply u b‖ ∈ Icc (a/2) (2*size K)
  constructor
  · rw [eq] at seen
    linarith only [seen.trans (norm_add_le _ _),err]
  have small := (u.2.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) unit)
  exact (norm_add_le _ _).trans (by linarith only [c₁,small,c₂])

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem finite_probe (hp : p.Positive) (span : full V (Natural.code r norm)) :
    ∃ a : ℝ, 0 < a ∧ ∃ H : ℕ, ∀ u ∈ box V (size K),
      ∃ E : Set (Path A), a ≤ p.law.real E ∧
        ∀ z ∈ E, ∀ k, H ≤ Reverse.front s z k →
          ‖apply u (Natural.B s c k z)‖ ∈ Icc (a/2) (2*size K) := by
  obtain ⟨a,pos,tested⟩ := probe r norm p hp span (size K)
  have tends : Tendsto (fun H => size K * period H) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (size K)
  obtain ⟨H,room⟩ := (tends.eventually_lt_const (half_pos pos)).exists
  refine ⟨a,pos,H,?_⟩
  intro u h
  obtain ⟨E,paid,seen⟩ := tested u h
  exact ⟨E,paid,fun z hz _ long => truncation r norm h room (seen z hz) long⟩


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Normalize after the second word. A common prefix then
acts isometrically on the projected difference of translations
whenever the remaining contraction ratios agree. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

theorem product_ratio (s : A → RatioMark K) (n k : ℕ) (x : Path A) :
    (multiply s (n+k) x).ratio =
      (multiply s n x).ratio * (multiply s k (shift n x)).ratio := by
  rw [multiply_add]
  rfl

theorem product_spin (s : A → RatioMark K) (V : Plane K) (n k : ℕ)
    (x : Path A) (z : Space K) :
    spin V (multiply s (n+k) x) z =
      spin V (multiply s n x) ((multiply s k (shift n x)).unitaryPart z) := by
  rw [multiply_add,spin_apply,compose_unitary]
  rfl

theorem product_drift (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n k : ℕ) (x : Path A) :
    drift s c V (n+k) x = (multiply s k (shift n x)).ratio⁻¹ •
      (drift s c V n x + spin V (multiply s n x) (Natural.B s c k (shift n x))) := by
  rw [drift,Record.displacement,product_ratio,Natural.B,Affine.split,←RatioMark.act_word,
    RatioMark.act_unitary,mul_inv_rev,←smul_smul,smul_add,inv_smul_smul₀
    (multiply s n x).pos.ne',map_smul,map_add]
  rfl

theorem drift_congr {x y : Path A} {n : ℕ} (h : block 0 n x = block 0 n y) :
    drift s c V n x = drift s c V n y := by
  rw [drift,drift,Record.displacement,Record.displacement,multiply_depends _ _ h,
    Natural.same_translation h]

theorem drift_scale (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n : ℕ) (x : Path A) :
    drift s c V n x = (multiply s n x).ratio⁻¹ • perpendicular V (Natural.B s c n x) := by
  rw [drift,Record.displacement,map_smul]

theorem shell (v : invariant s V) {m n : ℕ} {x y : Path A}
    (outer : block 0 m x = block 0 m y)
    (inner : (multiply s n (shift m x)).ratio = (multiply s n (shift m y)).ratio) :
    dist (drift s c V (m+n) x) (drift s c V (m+n) y) =
      dist (drift s c V n (shift m x)) (drift s c V n (shift m y)) := by
  rw [product_drift,product_drift,inner,multiply_depends _ _ outer,drift_congr outer,
    dist_smul₀,dist_add_left,rotate v,rotate v,(multiply s m y).unitaryPart.isometry.dist_eq,
    drift_scale s c V n,drift_scale s c V n,inner,dist_smul₀]

theorem shell_spin (v : invariant s V) {m n : ℕ} {x y : Path A}
    (outer : block 0 m x = block 0 m y) (z : Space K) :
    dist (spin V (multiply s (m+n) x) z) (spin V (multiply s (m+n) y) z) =
      dist (spin V (multiply s n (shift m x)) z) (spin V (multiply s n (shift m y)) z) := by
  rw [product_spin,product_spin,multiply_depends _ _ outer,rotate v,rotate v,
    (multiply s m y).unitaryPart.isometry.dist_eq]
  rfl


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The two words are inserted into the very same two-sided
exterior, with the right exterior beginning at position n. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable [Nonempty A]

def glued (n : ℕ) (x a z : Path A) :=
  Reverse.pin (block 0 n x) (a,future z)

theorem head (n : ℕ) (x a z : Path A) :
    block 0 n (glued n x a z) = block 0 n x := by
  unfold glued Reverse.pin
  rw [show ∀ b : Path A, block 0 n (splice 0 (a,b)) = block 0 n b from fun b => by
    simpa only [Nat.cast_zero] using after_splice 0 n a b,before_attach,read_extend]

theorem tail_letter (n : ℕ) (x a z : Path A) (i : ℤ) (hi : 0 ≤ i) :
    shift n (glued n x a z) i = z i := by
  have p : ¬ i + n < 0 := by omega
  have q : ¬ i + n < (n:ℤ) := by omega
  simp [MobiusOverlaps.Cuts.shift,glued,Reverse.pin,splice,attach,p,q,future,Int.toNat_of_nonneg hi]

theorem tail (n k : ℕ) (x a z : Path A) :
    block 0 k (shift n (glued n x a z)) = block 0 k z :=
  funext fun _ => tail_letter n x a z _ (by omega)

theorem outer (n k : ℕ) (x y a z : Path A) :
    block 0 k (shift (-(k:ℤ)) (glued n x a z)) =
      block 0 k (shift (-(k:ℤ)) (glued n y a z)) := by
  funext i
  have h : (i.val:ℤ) + -(k:ℤ) < 0 := by omega
  simp only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add,MobiusOverlaps.Cuts.shift,glued,Reverse.pin,splice,h,if_true]

theorem inserted_ratio (s : A → RatioMark K) (n k : ℕ) (x a z : Path A) :
    (multiply s (n+k) (glued n x a z)).ratio =
      (multiply s n x).ratio * (multiply s k z).ratio := by
  rw [product_ratio,multiply_depends _ _ (head n x a z),multiply_depends _ _ (tail n k x a z)]

theorem inserted_spin (s : A → RatioMark K) (V : Plane K) (n k : ℕ)
    (x a z : Path A) (e : Space K) :
    spin V (multiply s (n+k) (glued n x a z)) e =
      spin V (multiply s n x) ((multiply s k z).unitaryPart e) := by
  rw [product_spin,multiply_depends _ _ (head n x a z),multiply_depends _ _ (tail n k x a z)]

theorem inserted_drift (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n k : ℕ) (x a z : Path A) :
    drift s c V (n+k) (glued n x a z) = (multiply s k z).ratio⁻¹ •
      (drift s c V n x + spin V (multiply s n x) (Natural.B s c k z)) := by
  rw [product_drift,drift_congr (head n x a z),Natural.same_translation (tail n k x a z),
    multiply_depends _ _ (head n x a z),multiply_depends _ _ (tail n k x a z)]


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! A common exterior prefix starts h places before the target.
The paths are recentered at the same endpoint n+k. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

theorem collapse (a b : ℤ) (x : Path A) :
    shift b (shift a x) = shift (a+b) x := (congrFun (shift_add a b) x).symm

def past (N : ℕ) (X : Path A) := shift (-(N:ℤ)) X

variable [Nonempty A]

def endpoint (n k : ℕ) (x a z : Path A) :=
  shift ((n:ℤ)+k) (glued n x a z)

theorem last {l k : ℕ} (n : ℕ) (x y a z : Path A) (late : l ≤ k) :
    block 0 l (past l (endpoint n k x a z)) =
      block 0 l (past l (endpoint n k y a z)) := by
  funext i
  let j : ℤ := i.val + -(l:ℤ) + k
  have ok : 0 ≤ j := by unfold j; omega
  have e (b : Path A) :
      block 0 l (past l (endpoint n k b a z)) i = shift n (glued n b a z) j := by
    apply congrArg (glued n b a z)
    unfold j
    omega
  rw [e,e,tail_letter n x a z j ok,tail_letter n y a z j ok]

theorem inside (n k h : ℕ) (x a z : Path A) :
    shift h (past (h+(n+k)) (endpoint n k x a z)) = glued n x a z := by
  rw [past,endpoint,collapse,collapse,
    show (n:ℤ)+k + (-((h+(n+k):ℕ):ℤ)+h) = 0 by omega,shift_zero,id_eq]

theorem outside (n k h : ℕ) (x y a z : Path A) :
    block 0 h (past (h+(n+k)) (endpoint n k x a z)) =
      block 0 h (past (h+(n+k)) (endpoint n k y a z)) := by
  rw [past,past,endpoint,endpoint,collapse,collapse,
    show (n:ℤ)+k + -((h+(n+k):ℕ):ℤ) = -h by omega]
  exact outer n h x y a z

variable {n : ℕ} {x y : Path A}

theorem matching (same : (multiply s n x).ratio = (multiply s n y).ratio)
    (k h : ℕ) (a z : Path A) :
    (multiply s (n+k) (shift h (past (h+(n+k)) (endpoint n k x a z)))).ratio =
      (multiply s (n+k) (shift h (past (h+(n+k)) (endpoint n k y a z)))).ratio := by
  rw [inside,inside,inserted_ratio,inserted_ratio,same]

theorem equal_ratio (same : (multiply s n x).ratio = (multiply s n y).ratio)
    (k h : ℕ) (a z : Path A) :
    let N := h+(n+k)
    (multiply s N (past N (endpoint n k x a z))).ratio =
      (multiply s N (past N (endpoint n k y a z))).ratio := by
  dsimp only
  rw [product_ratio s h (n+k),product_ratio s h (n+k),matching same k h a z,
    multiply_depends _ _ (outside n k h x y a z)]


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Units and rotations of the shared outer prefix cancel.
Normalized translation difference is amplified by the inverse
suffix ratio, whereas angular difference is never amplified. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

def displacement (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (N : ℕ) (X Y : Path A) :=
  dist (drift s c V N (past N X)) (drift s c V N (past N Y))

def angle (s : A → RatioMark K) (V : Plane K)
    (N : ℕ) (X Y : Path A) (e : Space K) :=
  dist (spin V (multiply s N (past N X)) e) (spin V (multiply s N (past N Y)) e)

variable [Nonempty A] {n : ℕ} {x y : Path A}

theorem amplify (v : invariant s V)
    (same : (multiply s n x).ratio = (multiply s n y).ratio)
    (j k h : ℕ) (a z : Path A) :
    (4:ℝ)^j * (multiply s k z).ratio *
      displacement s c V (h+(n+k)) (endpoint n k x a z) (endpoint n k y a z) =
        ‖apply (test s c V n j x y) (Natural.B s c k z)‖ := by
  rw [displacement,shell v (outside n k h x y a z) (matching same k h a z),inside,inside,
    inserted_drift,inserted_drift,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr
      (multiply s k z).pos).le,test_value,norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4^j),mul_assoc,
    mul_inv_cancel_left₀ (multiply s k z).pos.ne',dist_eq_norm]

theorem steady (v : invariant s V)
    {j : ℕ} (small : ‖test s c V n j x y‖ ≤ size K)
    (k h : ℕ) (a z : Path A) {e : Space K} (unit : ‖e‖ ≤ 1) :
    (4:ℝ)^j * angle s V (h+(n+k)) (endpoint n k x a z) (endpoint n k y a z) e ≤ size K := by
  let u := test s c V n j x y
  let b := (multiply s k z).unitaryPart e
  have piece : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  have bd : ‖b‖ ≤ 1 := ((multiply s k z).unitaryPart.norm_map _).trans_le unit
  have le := (u.2.le_opNorm b).trans
    ((mul_le_of_le_one_right (norm_nonneg _) bd).trans (piece.trans small))
  unfold u at le
  rw [linear_test,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4^j),
    ←dist_eq_norm] at le
  rw [angle,shell_spin v (outside n k h x y a z),inside,inside,inserted_spin,inserted_spin]
  exact le


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Exact scale comparisons between base-four annuli and
base-two observations, including the bounded overshoot. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}

theorem ratio_time (s : A → RatioMark K) (k : ℕ) (z : Path A) :
    (multiply s k z).ratio = tolerance (Reverse.front s z k) := by
  have eq : bits (multiply s k z).ratio = bits (tolerance (Reverse.front s z k)) := by
    rw [RatioMark.cost_word,Angles.bits_tolerance]
  exact le_antisymm ((Ball.order (multiply s k z).pos (tolerance_pos _)).mp eq.ge)
    ((Ball.order (tolerance_pos _) (multiply s k z).pos).mp eq.le)

theorem power (j : ℕ) (u : ℝ) : 4^j * tolerance u = tolerance (u-2*j) := by
  rw [show (4:ℝ)^j = 2^(2*j) by rw [pow_mul]; norm_num,tolerance_cost]
  push_cast
  rfl

variable {t j H : ℕ} {h d m M l ε : ℝ}

theorem factor (early : 2*j-t ≤ l) (late : l ≤ 2*j-t+h) :
    (4:ℝ)^j * tolerance l * period t ∈ Icc (tolerance h) 1 := by
  rw [mul_assoc,period,←Grid.tolerance_add,power]
  refine ⟨tolerance_anti (by linarith only [late]),?_⟩
  have cap : tolerance 0 = 1 := by simp [tolerance]
  exact (tolerance_anti (show (0:ℝ) ≤ l+t-2*j by linarith only [early])).trans_eq cap

theorem compare_scale (pos : 0 < m) (late : 2*j-t ≤ l) (early : l ≤ 2*j-t+h)
    (at_scale : (4:ℝ)^j * tolerance l * d ∈ Icc m M) :
    d ∈ Icc (m * period t) ((M / tolerance h) * period t) := by
  have cap := factor late early
  have a : 0 < 4^j * tolerance l := mul_pos (by positivity) (tolerance_pos l)
  have nz := tolerance_pos h
  have nonneg := pos.le.trans (at_scale.1.trans at_scale.2)
  constructor
  · apply le_of_mul_le_mul_left _ a
    linarith only [mul_le_mul_of_nonneg_left cap.2 pos.le,at_scale.1]
  apply le_of_mul_le_mul_left _ a
  have le := mul_le_mul_of_nonneg_left cap.1 (div_nonneg nonneg nz.le)
  rw [div_mul_cancel₀ _ nz.ne'] at le
  linarith only [le,at_scale.2]

theorem compare_angle (ready : t + H ≤ 2*j) (positive : 0 < M)
    (room : M * period H ≤ ε) (paid : (4:ℝ)^j * d ≤ M) : d ≤ ε * period t := by
  have cap : 1 ≤ 4^j * (period H * period t) := by
    rw [period,period,←Grid.tolerance_add,power]
    have le : (H:ℝ) + t ≤ 2*j := by
      exact_mod_cast (show H + t ≤ 2*j by omega)
    exact le_of_eq_of_le (by simp [tolerance] : (1:ℝ) = tolerance 0)
      (tolerance_anti (sub_nonpos.mpr le))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^j)
  have pay := mul_le_mul_of_nonneg_left room
    (mul_pos (by positivity : (0:ℝ) < 4^j) (period_pos t)).le
  linarith only [pay,paid,mul_le_mul_of_nonneg_left cap positive.le]


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Crossing a high threshold at the endpoint forces the entire
target and its selected suffix to lie inside the comparison word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

theorem crossing {M : ℕ} {u : ℝ} (x : Path A) (big : rear s x M < u) :
    ∃ h, rear s x (h+M) ∈ Icc u (u+r.hi) := by
  have existsN : ∃ h, u ≤ rear s x (h+M) := by
    let d := ⌈u/r.lo⌉₊
    have le : u ≤ r.lo*d := by
      rw [mul_comm]
      exact (div_le_iff₀ r.positive).mp (Nat.le_ceil _)
    refine ⟨d,le.trans ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_add_right d M)) r.positive.le) (Natural.duration r _ _).1
  refine ⟨Nat.find existsN,Nat.find_spec existsN,?_⟩
  cases e : Nat.find existsN with
  | zero =>
    have h := Nat.find_spec existsN
    rw [e,zero_add] at h
    exact (big.not_ge h).elim
  | succ k =>
    have low : rear s x (k+M) < u :=
      lt_of_not_ge (Nat.find_min existsN (show k < Nat.find existsN by omega))
    have high := (rear_bound r x (show k+M ≤ k+1+M by omega)).2
    push_cast at high
    linarith only [high,low]

variable [Nonempty A]

theorem clock_endpoint (s : A → RatioMark K) (n k : ℕ) (x a z : Path A) :
    rear s (endpoint n k x a z) (n+k) = front s x n + front s z k := by
  change front s (past (n+k) (endpoint n k x a z)) (n+k) = _
  have e : past (n+k) (endpoint n k x a z) = glued n x a z := by
    rw [past,endpoint,collapse,show (n:ℤ)+k + -((n+k:ℕ):ℤ) = 0 by omega,shift_zero,id_eq]
  unfold front
  rw [e,←RatioMark.cost_word,inserted_ratio,bits,Real.log_mul
    (multiply s n x).pos.ne' (multiply s k z).pos.ne',neg_add,add_div,
    ←RatioMark.cost_word,←RatioMark.cost_word]
  rfl

theorem endpoint_cross {n k : ℕ} {u P : ℝ} (x a z : Path A)
    (late : front s z k ≤ u+r.hi)
    (enough : r.hi*n + (u+r.hi) < P) :
    ∃ h, rear s (endpoint n k x a z) (h+(n+k)) ∈ Icc P (P+r.hi) := by
  apply crossing r
  rw [clock_endpoint]
  exact (add_le_add (Natural.duration r _ _).2 late).trans_lt enough


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The outstanding endpoint estimate is a single small
measurable set covering the jump pairs at one depth t. The
common suffix length L may depend on the whole depth range. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
variable {c : A → Space K} {V : Plane K}

def excludes (c : A → Space K) (V : Plane K)
    (P : ℝ) (t L : ℕ) (m M ε : ℝ) (G : Set (Path A)) :=
  ∀ (X Y : Path A) (N : ℕ), rear s X N ∈ Icc P (P+r.hi) →
    block 0 L (past L X) = block 0 L (past L Y) →
    (multiply s N (past N X)).ratio = (multiply s N (past N Y)).ratio →
    displacement s c V N X Y ∈ Icc (m * period t) (M * period t) →
    (∀ e, ‖e‖ ≤ 1 → angle s V N X Y e ≤ ε * period t) → X ∈ G ∨ Y ∈ G

def jumps [MeasurableSpace A] (c : A → Space K) (V : Plane K) (p : Process A) :=
  ∀ m : ℝ, 0 < m → ∀ M : ℝ, 0 < M → ∀ γ : ℝ, 0 < γ →
  ∃ ε : ℝ, 0 < ε ∧ ∃ L T : ℕ, ∀ᶠ P : ℝ in atTop,
    ∃ t ≤ T, ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧ excludes r c V P t L m M ε G

def peak (r : ClockRange s) := 2*size K / tolerance r.hi

theorem peak_pos : 0 < peak r :=
  div_pos (mul_pos (by norm_num) (size_pos K)) (tolerance_pos _)

variable [Nonempty A] {n k j L t H : ℕ} {a ε P : ℝ} {G : Set (Path A)}
  {x y z : Path A}

theorem forces (v : invariant s V) (same : (multiply s n x).ratio = (multiply s n y).ratio)
    (pa : 0 < a) (small : ‖test s c V n j x y‖ ≤ size K)
    (seen : ‖apply (test s c V n j x y) (Natural.B s c k z)‖ ∈ Icc (a/2) (2*size K))
    (clock : front s z k ∈ Icc ((2:ℝ)*j-t) ((2:ℝ)*j-t+r.hi))
    (late : L ≤ k) (ready : t+H ≤ 2*j) (room : size K * period H ≤ ε)
    (enough : r.hi*n + ((2:ℝ)*j-t+r.hi) < P)
    (testG : excludes r c V P t L (a/2) (peak r) ε G) (b : Path A) :
    endpoint n k x b z ∈ G ∨ endpoint n k y b z ∈ G := by
  obtain ⟨h,cross⟩ := endpoint_cross r x b z clock.2 enough
  refine testG _ _ _ cross (last _ _ _ _ _ late) (equal_ratio same k h b z) ?_ ?_
  · apply compare_scale (half_pos pa) clock.1 clock.2
    rwa [← ratio_time,amplify v same]
  intro e he
  exact compare_angle ready (size_pos K) room (steady v small k h b z he)


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! At fixed word length only finitely many annuli can carry
an edge. No quantitative bound on the last one is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem finite_time {J : Type*} [Fintype J] {n : ℕ} {Y : J → Path A → ℝ}
    (h : ∀ a, (words A n).Known (Y a)) :
    ∀ᶠ j : ℕ in atTop, ∀ a x y, (4:ℝ)^j * |Y a x - Y a y| ≤ 1 → Y a x = Y a y := by
  have pair : ∀ᶠ j : ℕ in atTop, ∀ a, ∀ x y : Word A n,
      (4:ℝ)^j * |Y a (extend x) - Y a (extend y)| ≤ 1 →
      Y a (extend x) = Y a (extend y) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases same : Y a (extend x) = Y a (extend y)
    · exact Eventually.of_forall fun _ _ => same
    have gap := abs_pos.mpr (sub_ne_zero.mpr same)
    have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const gap
    filter_upwards [t.eventually (eventually_gt_atTop 1)] with j big
    exact fun small => (not_le_of_gt big small).elim
  filter_upwards [pair] with j ok
  intro a x y small
  have fixed (z : Path A) : Y a (extend (block 0 n z)) = Y a z :=
    h a _ _ (read_extend _)
  simpa only [fixed] using ok a (block 0 n x) (block 0 n y) (by
    rw [fixed,fixed]
    exact small)

theorem last_edge (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (n : ℕ) :
    ∃ d : ℕ, ∀ j x y, near s c V F n j x y → ¬near s c V F n (j+1) x y → j < d := by
  have m := finite_time (Mesh.known s c (Record.moving V F) n)
  have f := finite_time (Record.fixed_known (s := s) (c := c) (F := F) n)
  obtain ⟨d,ok⟩ := eventually_atTop.mp (m.and f)
  refine ⟨d,?_⟩
  intro j x y close miss
  by_contra! le
  obtain ⟨a,b⟩ := ok j le
  apply miss
  constructor
  · intro i
    rw [a i x y (close.1 i),sub_self,abs_zero,mul_zero]
    exact zero_le_one
  intro i
  rw [b i x y (close.2 i),sub_self,abs_zero,mul_zero]
  exact zero_le_one


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! A jump for either endpoint implies the membership used by
the reverse charge, with one and the same observation depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {n k i o t : ℕ} {x z b : Path A} {G : Set (Path A)}

theorem reaches_terminal
    (clock : front s z k ∈ Icc ((2:ℝ)*(o+i:ℕ)-t) ((2:ℝ)*(o+i:ℕ)-t+r.hi))
    (hit : endpoint n k x b z ∈ G) :
    glued n x b z ∈ (sequence r n (2*o-t) i).reach G := by
  have eq : front s (shift n (glued n x b z)) k = front s z k :=
    front_same fun _ _ => tail_letter _ _ _ _ _ (by omega)
  have within : glued n x b z ∈ band r n (2*o-t+2*i) k := by
    change front s (shift n (glued n x b z)) k ∈
      Icc ((2:ℝ)*o-t+2*i) ((2:ℝ)*o-t+2*i+r.hi)
    rw [eq,show (2:ℝ)*o-t+2*i = 2*((o+i:ℕ):ℝ)-t by push_cast; ring]
    exact clock
  exact mem_iUnion₂.mpr ⟨k,band_size r within,within,hit⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem ready {T L H N : ℕ} (large : T + H + N + ⌈r.hi * L⌉₊ ≤ o) (early : t ≤ T)
    (i : ℕ) :
    t+H ≤ 2*(o+i) ∧ (N:ℝ) ≤ 2*((o+i:ℕ):ℝ)-t ∧ r.hi * L ≤ 2*((o+i:ℕ):ℝ)-t := by
  refine ⟨by omega,?_,?_⟩
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show N + t ≤ 2*(o+i) by omega)
  refine (Nat.le_ceil _).trans ?_
  rw [le_sub_iff_add_le]
  exact_mod_cast (show ⌈r.hi * L⌉₊ + t ≤ 2*(o+i) by omega)


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! Quantifiers of the probe reduction. The jump estimate
can be chosen after the word length is known, but its maximum
observation depth is uniform in that length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem jumps.detect (hp : p.Positive) (span : full V (Natural.code r norm))
    (v : invariant s V) (f : invariant s F) (sub : V ≤ F) (h : jumps r c V p) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ γ : ℝ, 0 < γ → ∀ᶠ o : ℕ in atTop,
      ∀ n : ℕ, ∀ Z : Cells (Path A),
        detected r p n o (Record.common s F Z n)
          (Mesh.readings s c (Record.moving V F) n) (Record.fixed s c F n) σ γ := by
  obtain ⟨a,pa,N,probe⟩ := finite_probe r norm p hp span
  refine ⟨a/6,by positivity,?_⟩
  intro γ pg
  obtain ⟨ε,pe,L,T,good⟩ := h _ (half_pos pa) _ (peak_pos r) γ pg
  have tends : Tendsto (fun H => size K * period H) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (size K)
  obtain ⟨H,small⟩ := (tends.eventually_lt_const pe).exists
  filter_upwards [eventually_ge_atTop (T+H+N+⌈r.hi * L⌉₊)] with o large
  intro n Z
  obtain ⟨d,final⟩ := last_edge s c V F n
  obtain ⟨P,⟨t,early,G,mg,cost,exclude⟩,high⟩ :=
    (good.and (eventually_gt_atTop (r.hi*n + (2*(d:ℝ)+r.hi)))).exists
  refine ⟨2*o-t,G,mg,cost,?_⟩
  intro i x y hy close apart
  have under := final (o+i) x y close apart
  have enough : r.hi*n + ((2:ℝ)*(o+i:ℕ)-t+r.hi) < P := by
    have le : ((o+i:ℕ):ℝ) < d := by exact_mod_cast under
    linarith only [le,high,Nat.cast_nonneg (α := ℝ) t]
  have cap := upper f hy close
  have visible : test s c V n (o+i) x y ∈ box V (size K) :=
    ⟨lower f sub hy apart,cap,silent_test v⟩
  obtain ⟨E,mass,seen⟩ := probe _ visible
  refine ⟨E,by linarith only [mass],?_⟩
  intro z hz b
  obtain ⟨angle,wide,long⟩ := ready r (H := H) (N := N) (L := L) large early i
  have positive := (Nat.cast_nonneg (α := ℝ) N).trans wide
  obtain ⟨k,clock⟩ := reaches r z positive
  have late : L ≤ k := by
    have h₁ := long.trans (clock.1.trans (Natural.duration r k z).2)
    exact_mod_cast le_of_mul_le_mul_left h₁ (r.positive.trans_le r.ordered)
  have h₀ := seen z hz k (wide.trans clock.1)
  have hit := forces r v (common_ratio hy).symm pa cap h₀ clock late angle small.le enough exclude b
  exact hit.imp (reaches_terminal r clock) (reaches_terminal r clock)


end Probe
end CutOverlaps.Dictionary.MetricCode
end

/-! The annulus certificate, conditional only on the endpoint
jump estimate. The excluded set of words precedes the choice
of precision and the law of the observation experiment. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Probe
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def covered (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (p : Process A) :=
  ∀ η : ℝ, 0 < η → ∃ U : ℕ → Set (Path A),
    (∀ n, Reverse.reads n (U n) ∧ MeasurableSet (U n) ∧ p.law.real (U n)ᶜ ≤ η) ∧
    ∀ D : ℝ, 0 < D → ∀ δ : ℝ, 0 < δ → ∀ᶠ o : ℕ in atTop,
      ∀ n : ℕ, 0 < n → ∀ μ : Measure (Path A), Dominates p.law μ D → μ (U n)ᶜ = 0 →
      ∀ Z : Cells (Path A), ∃ B,
        Annulus.events (words A n) B ∧
        Annulus.retained μ (words A n) (Record.common s F Z n)
          (Mesh.readings s c (Record.moving V F) n) (Record.fixed s c F n) o B ∧
        Annulus.expense μ B (δ*n)

theorem jumps.cover (hp : p.Positive) (span : full V (Natural.code r norm))
    (v : invariant s V) (f : invariant s F) (sub : V ≤ F)
    (h : jumps r c V p) : covered s c V F p := by
  obtain ⟨σ,pos,det⟩ := h.detect r norm p hp span v f sub
  intro η cheap
  obtain ⟨d,_,few,build⟩ :=
    Reverse.reverse_cover (J := K × Option K) (T := K) r p pos cheap
  refine ⟨Reverse.guard p d σ,fun n =>
    ⟨Reverse.guard_reads p d σ,Reverse.guard_meas p d σ n,few n⟩,?_⟩
  intro D pd δ fee
  obtain ⟨γ,small,work⟩ := build D pd δ fee
  filter_upwards [det γ small] with o ok
  intro n hn μ dom guard Z
  exact work n hn μ dom guard o _ _ _ (ok n Z)


end Probe
end CutOverlaps.Dictionary.MetricCode
end
