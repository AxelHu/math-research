import CutOverlaps.ConformalDensity
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! An intrinsic chart with pole off the entire original domain.
The reciprocal eigenline already constructed for the density
argument supplies this pole. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

def Chart.Regular (c : Chart K) (S : Set E) : Prop := ∀ x ∈ S, c.change.den x ≠ 0

theorem Represents.mem {u : hull K} {p : Option E} (rep : Represents u p) :
    p ∈ sphere (hull K) := by
  obtain ⟨a,ha,e⟩ := rep
  exact ((hull K).smul_mem_iff ha).mp (show a • ray p ∈ hull K by rw [←e]; exact u.property)

namespace Core
variable [FiniteDimensional ℝ E] [Nonempty A]

theorem rich (q : Core Ω f) (ho : o ∈ Ω) (K_eq : K = range (point f o))
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) : Rich K := by
  rw [K_eq]
  exact rich_infinite (q.infinite ho (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))

theorem chart (q : Core Ω f) (ho : o ∈ Ω) (K_eq : K = range (point f o))
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) : ∃ c : Chart K, c.Regular Ω := by
  let i := Classical.arbitrary A
  obtain ⟨x,hx,fix⟩ := q.fixed ho i
  rw [←K_eq] at hx
  have h : ∀ a, (f a).forward K := by rw [K_eq]; exact q.range_forward ho
  have grow (y : E) (hy : y ∈ K) (e : (f i).act (some y) = some y) :
      1 < (f i).weight (some y) := by
    rw [K_eq] at hy
    exact q.growth (q.range_inside ho hy) e
  obtain ⟨v,p,rep,out,s⟩ := Lift.poles (h i) (q.rich ho K_eq moves) hx fix grow
  obtain ⟨c,inf,_⟩ := Chart.flatten rep.mem (show some x ∈ sphere (hull K) from in_hull hx)
    (fun e => out ⟨x,hx,e.symm⟩)
  refine ⟨c,?_⟩
  intro y hy
  apply c.change.den_nonzero.mpr
  intro bad
  have eq := c.change.act.injective (inf.trans bad.symm)
  subst p
  obtain ⟨e,w⟩ := rep.eigen (f i) (h i) s.second
  obtain ⟨z,hz,ez⟩ := q.lands i y hy
  have yz := Option.some.inj (e.symm.trans ez)
  subst z
  exact (q.growth hz e).not_ge (w.le.trans (inv_lt_one_of_one_lt₀ s.grow).le)
end Core

namespace Chart
variable (c : Chart K)

theorem on_plane {x : E} (hx : some x ∈ sphere (hull K)) (nz : c.change.den x ≠ 0) :
    c.change.value x ∈ c.W := by
  have t := (c.membership _).mpr hx
  rw [c.change.finite nz,point_in_plane] at t
  exact t

def embed (h : c.Regular K) (x : K) : c.W :=
  ⟨_,c.on_plane (in_hull x.property) (h _ x.property)⟩

theorem embed_action (h : c.Regular K) (x : K) :
    c.change.act (some x.val) = some (c.embed h x).val := c.change.finite (h _ x.property)

theorem embed_dist (h : c.Regular K) (x y : K) :
    dist (c.embed h x) (c.embed h y) ^ 2 =
      c.change.scale (some x.val) * c.change.scale (some y.val) * dist x y ^ 2 :=
  c.change.distance (c.embed_action h x) (c.embed_action h y)

theorem Regular.sub {c : Chart K} {S T : Set E} (r : c.Regular S) (h : T ⊆ S) :
    c.Regular T := fun _ hx => r _ (h hx)

end Chart

end CutOverlaps.Lorentz
end

/-! A metric chart for the true intrinsic dimension. The two-sided
bounds are independent of the word lengths and the law. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

open scoped NNReal
variable [FiniteDimensional ℝ E]

theorem Lift.window (F : Lift E) {D : Set E} (live : D.Nonempty) (compact : IsCompact D)
    (h : ∀ x ∈ D, F.den x ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ D, F.scale (some x) ∈ Icc a b := by
  have cont : ContinuousOn (fun x => F.scale (some x)) D :=
    fun _ hx => (F.scale_cont (h _ hx)).continuousWithinAt
  obtain ⟨x,_,l⟩ := compact.exists_isMinOn live cont
  obtain ⟨y,_,u⟩ := compact.exists_isMaxOn live cont
  exact ⟨_,_,F.scale_pos (some x),F.scale_pos (some y),fun _ hz => ⟨l hz,u hz⟩⟩

namespace Chart
variable (c : Chart K)

theorem dimension_eq : finrank ℝ c.W = dimension K := by
  rw [dimension,c.rank,Nat.add_sub_cancel]

theorem bilipschitz (h : c.Regular K) (live : K.Nonempty) (compact : IsCompact K) :
    ∃ C D : ℝ≥0, LipschitzWith C (c.embed h) ∧ AntilipschitzWith D (c.embed h) := by
  obtain ⟨a,b,ha,hb,p⟩ := c.change.window live compact h
  refine ⟨⟨b,hb.le⟩,⟨a⁻¹,(inv_pos.mpr ha).le⟩,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist _ _ ≤ b * dist x y
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg hb.le dist_nonneg)).mp
    rw [c.embed_dist,mul_pow,sq b]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (p _ x.property).2 (p _ y.property).2 (c.change.scale_pos _).le hb.le)
      (sq_nonneg _)
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  change dist x y ≤ a⁻¹ * dist _ _
  rw [le_inv_mul_iff₀ ha]
  apply (sq_le_sq₀ (mul_nonneg ha.le dist_nonneg) dist_nonneg).mp
  rw [c.embed_dist,mul_pow,sq a]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (p _ x.property).1 (p _ y.property).1 ha.le (c.change.scale_pos _).le)
    (sq_nonneg _)
end Chart

theorem Core.embedding [Nonempty A] [Finite A] (q : Core Ω f) (ho : o ∈ Ω)
    (K_eq : K = range (point f o)) (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ∃ (c : Chart K) (h : c.Regular K) (C D : ℝ≥0),
      finrank ℝ c.W = dimension K ∧
      LipschitzWith C (c.embed h) ∧ AntilipschitzWith D (c.embed h) := by
  obtain ⟨c,reg⟩ := q.chart ho K_eq moves
  have h : c.Regular K := reg.sub (by rw [K_eq]; exact (q.range_inside ho).trans q.inside)
  obtain ⟨C,D,b⟩ := c.bilipschitz h (q.rich ho K_eq moves).1
    (by rw [K_eq]; exact q.compact_range ho)
  exact ⟨c,h,C,D,c.dimension_eq,b⟩

end CutOverlaps.Lorentz
end

/-! Flattening as a simultaneous linear and projective equivalence.
All subsequent conjugations take place on the minimal sphere. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Chart

def insertPoint (W : Submodule ℝ E) : Option W → Option E := Option.map Subtype.val

def insertSpace (W : Submodule ℝ E) : Space W →ₗ[ℝ] Space E :=
  (plane W).subtype.comp (planeEquiv W).toLinearMap

theorem insert_inj (W : Submodule ℝ E) : Function.Injective (insertPoint W) := by
  intro x y h
  cases x <;> cases y <;> simp [insertPoint] at h ⊢
  exact h

theorem insert_space_inj (W : Submodule ℝ E) : Function.Injective (insertSpace W) :=
  fun _ _ h => (planeEquiv W).injective (Subtype.ext h)

theorem inserted_ray (W : Submodule ℝ E) (p : Option W) :
    insertSpace W (ray p) = ray (insertPoint W p) := by cases p <;> rfl

theorem inserted_pair (W : Submodule ℝ E) (u v : Space W) :
    pair (insertSpace W u) (insertSpace W v) = pair u v := rfl

theorem insert_mem (W : Submodule ℝ E) (p : Option E) :
    p ∈ range (insertPoint W) ↔ p ∈ sphere (plane W) := by
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | none => exact infty_in_plane W
    | some x => exact point_in_plane.mpr x.property
  intro h
  cases p with
  | none => exact ⟨none,rfl⟩
  | some x => exact ⟨some ⟨x,point_in_plane.mp h⟩,rfl⟩

variable (c : Chart K)

def space : hull K ≃ₗ[ℝ] Space c.W :=
  (c.change.linear.ofSubmodules _ _ c.flat).trans (planeEquiv c.W).symm

theorem space_apply (x : hull K) : insertSpace c.W (c.space x) = c.change.linear x.val := rfl

theorem space_pair (x y : hull K) : pair (c.space x) (c.space y) = restrictedForm K x y := by
  rw [←inserted_pair,c.space_apply,c.space_apply,c.change.preserves]
  rfl

def points : sphere (hull K) ≃ Option c.W :=
  (c.change.act.subtypeEquiv (p := fun x => x ∈ sphere (hull K))
    (q := fun x => x ∈ range (insertPoint c.W))
    (fun x => ((insert_mem c.W _).trans (c.membership x)).symm)).trans
    (Equiv.ofInjective _ (insert_inj c.W)).symm

theorem points_apply (x : sphere (hull K)) :
    insertPoint c.W (c.points x) = c.change.act x.val := by
  let z : range (insertPoint c.W) :=
    ⟨_,(insert_mem c.W _).mpr ((c.membership _).mpr x.property)⟩
  exact congrArg Subtype.val ((Equiv.ofInjective _ (insert_inj c.W)).apply_symm_apply z)

def based (x : sphere (hull K)) : hull K := ⟨ray x.val,x.property⟩

theorem space_ray (x : sphere (hull K)) :
    c.space (based x) = c.change.weight x.val • ray (c.points x) := by
  apply insert_space_inj
  rw [c.space_apply,map_smul,inserted_ray,c.points_apply]
  exact c.change.action _

theorem points_embed (h : c.Regular K) (x : K) :
    c.points ⟨some x.val,in_hull x.property⟩ = some (c.embed h x) := by
  apply insert_inj
  rw [c.points_apply]
  exact c.embed_action _ _
end Chart

end CutOverlaps.Lorentz
end

/-! The finite image of K in an intrinsic chart has full spherical
span with no appeal to analyticity or connectedness. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Chart
variable (c : Chart K)

theorem flat_span (r : c.Regular K) : hull (range (c.embed r)) = ⊤ := by
  let Z := (hull (range (c.embed r))).comap c.space.toLinearMap
  have e : hull K ≤ Z.map (hull K).subtype := by
    apply sphere_minimal.mpr
    intro x hx
    change ray (some x) ∈ Z.map (hull K).subtype
    refine ⟨pointRay hx,?_,rfl⟩
    change c.space (based ⟨some x,in_hull hx⟩) ∈ hull (range (c.embed r))
    rw [c.space_ray,c.points_embed r ⟨x,hx⟩]
    exact Submodule.smul_mem _ _ (in_hull (mem_range_self _))
  rw [eq_top_iff]
  intro x _
  obtain ⟨y,rfl⟩ := c.space.surjective x
  obtain ⟨z,hz,t⟩ := e y.property
  have t' : z = y := Subtype.ext t
  subst z
  exact hz

theorem flat_rich (r : c.Regular K) (rich : K.Infinite) :
    (range (c.embed r)).Infinite := by
  have inj : Function.Injective (c.embed r) := by
    intro x y e
    have t := (c.embed_action r x).trans ((congrArg (fun z : c.W => some z.val) e).trans
      (c.embed_action r y).symm)
    exact Subtype.ext (Option.some.inj (c.change.act.injective t))
  letI := rich.to_subtype
  exact Set.infinite_range_of_injective inj
end Chart

end CutOverlaps.Lorentz
end

/-! An open patch of the intrinsic plane and its compact core.
Only points of the minimal generalized sphere are retained. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Filter Topology
namespace Chart
variable (c : Chart K) {D : Set E}

def patch (D : Set E) : Set c.W :=
  {z | ∃ x ∈ D, c.change.act (some x) = some z.val}

theorem patch_mono {D' : Set E} (h : D ⊆ D') : c.patch D ⊆ c.patch D' := by
  rintro _ ⟨x,hx,e⟩
  exact ⟨x,h hx,e⟩

theorem patch_source {z : c.W} {x : E} (e : c.change.act (some x) = some z.val) :
    some x ∈ sphere (hull K) := by
  apply (c.membership _).mp
  rw [e]
  exact point_in_plane.mpr z.property

theorem patch_range (r : c.Regular K) : c.patch K = range (c.embed r) := by
  apply Subset.antisymm
  · rintro z ⟨x,hx,e⟩
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    exact Option.some.inj ((c.embed_action r _).symm.trans e)
  rintro z ⟨x,rfl⟩
  exact ⟨x,x.property,c.embed_action r x⟩

variable [FiniteDimensional ℝ E]

theorem compact_patch (r : c.Regular D) (compact : IsCompact D) : IsCompact (c.patch D) := by
  have cont : ContinuousOn c.change.value D :=
    fun _ hx => (c.change.value_smooth (r _ hx)).continuousAt.continuousWithinAt
  have eq : c.patch D = Subtype.val ⁻¹' (c.change.value '' D) := by
    ext z
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x,hx,c.change.value_eq e⟩
    rintro ⟨x,hx,e⟩
    exact ⟨x,hx,(c.change.finite (r _ hx)).trans (congrArg some e)⟩
  rw [eq]
  exact c.W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
    (compact.image_of_continuousOn cont)

theorem open_patch (op : IsOpen D) : IsOpen (c.patch D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨x,hx,e⟩
  let F := c.change⁻¹
  have v : F.act (some z.val) = some x := c.change.act.symm_apply_eq.mpr e.symm
  have nz : F.den z.val ≠ 0 := F.den_nonzero.mpr (by rw [v]; simp)
  have cd : ContinuousAt (fun u : c.W => F.den u.val) z :=
    (F.den_smooth _).continuousAt.comp continuous_subtype_val.continuousAt
  have cv : ContinuousAt (fun u : c.W => F.value u.val) z :=
    (F.value_smooth nz).continuousAt.comp continuous_subtype_val.continuousAt
  have dz : F.value z.val ∈ D := (F.value_eq v).symm ▸ hx
  filter_upwards [cd.eventually_ne nz,cv.eventually (op.mem_nhds dz)] with y hy h
  refine ⟨_,h,?_⟩
  exact (c.change.act.apply_eq_iff_eq_symm_apply).mpr (F.finite hy).symm
end Chart

end CutOverlaps.Lorentz
end

/-! Restrict a lift to the flat coordinate of the intrinsic sphere.
The scaling factor changes by a ratio of the two endpoint factors. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

namespace Chart
variable (c : Chart K) [FiniteDimensional ℝ E] {F : Lift E} (h : F.forward K)

def localAction : Equiv.Perm (sphere (hull K)) :=
  F.act.subtypeEquiv fun x => by
    have a := F.mem_sphere (hull K) x
    rw [F.span_onto h] at a
    exact a.symm

def localMap : hull K ≃ₗ[ℝ] hull K := F.linear.ofSubmodules _ _ (F.span_onto h)

theorem local_applied (x : sphere (hull K)) :
    localMap h (based x) = F.weight x.val • based (localAction h x) :=
  Subtype.ext (F.action _)

def inChart : Lift c.W where
  linear := c.space.symm.trans ((localMap h).trans c.space)
  preserves := by
    intro x y
    obtain ⟨x,rfl⟩ := c.space.surjective x
    obtain ⟨y,rfl⟩ := c.space.surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,c.space_pair]
    exact F.onHull_pair h x y
  act := c.points.symm.trans ((localAction h).trans c.points)
  weight := fun x =>
    (c.change.weight (c.points.symm x).val)⁻¹ * (F.weight (c.points.symm x).val *
      c.change.weight (F.act (c.points.symm x).val))
  pos := fun _ => mul_pos (inv_pos.mpr (c.change.pos _)) (mul_pos (F.pos _) (c.change.pos _))
  action := by
    intro x
    obtain ⟨y,rfl⟩ := c.points.surjective x
    simp only [LinearEquiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    have t : c.space.symm (ray (c.points y)) =
        (c.change.weight y.val)⁻¹ • based y := by
      apply c.space.injective
      rw [LinearEquiv.apply_symm_apply,map_smul,c.space_ray,inv_smul_smul₀ (c.change.pos _).ne']
    rw [t,map_smul,local_applied,map_smul,map_smul,c.space_ray,smul_smul,smul_smul,mul_assoc]
    rfl

theorem inChart_act (x : sphere (hull K)) :
    (c.inChart h).act (c.points x) = c.points (localAction h x) := by
  simp only [inChart,Equiv.trans_apply,Equiv.symm_apply_apply]

theorem inChart_scale (x : sphere (hull K)) :
    (c.inChart h).scale (c.points x) * c.change.scale x.val =
    F.scale x.val * c.change.scale (F.act x.val) := by
  simp only [Lift.scale,inChart,Equiv.symm_apply_apply]
  field_simp [(c.change.pos _).ne',(F.pos _).ne']

theorem inChart_embed (r : c.Regular K) (x y : K) (e : F.act (some x.val) = some y.val) :
    (c.inChart h).act (some (c.embed r x)) = some (c.embed r y) := by
  rw [←c.points_embed,←c.points_embed,c.inChart_act]
  exact congrArg c.points (Subtype.ext e)

theorem inChart_forward (r : c.Regular K) : (c.inChart h).forward (range (c.embed r)) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,e⟩ := h _ x.property
  exact ⟨_,mem_range_self _,c.inChart_embed h r x ⟨y,hy⟩ e⟩
end Chart

end CutOverlaps.Lorentz
end
