import CutOverlaps.ConformalChart
import CutOverlaps.PairCurveBalls

/-! Conjugated generators satisfy the same compact containment
hypothesis. In particular the reduction to full span does not
assume an invariant connected chart. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem Core.interior (q : Core Ω f) : q.I ⊆ interior Ω := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x q.c.margin)
  intro y hy
  apply q.outer
  exact Classical.byContradiction fun bad => (q.c.far _ hx _ bad).not_gt hy

namespace Chart
variable (c : Chart K)

def family (f : A → Lift E) (h : ∀ i, (f i).forward K) (i : A) := c.inChart (h i)

theorem family_moves (h : ∀ i, (f i).forward K)
    (moves : ¬∃ p : Option E, ∀ i, (f i).act p = p) :
    ¬∃ p : Option c.W, ∀ i, (c.family f h i).act p = p := by
  rintro ⟨p,hp⟩
  obtain ⟨x,rfl⟩ := c.points.surjective p
  apply moves
  refine ⟨x.val,fun i => ?_⟩
  exact congrArg Subtype.val (c.points.injective ((c.inChart_act (h i) x).symm.trans (hp i)))

theorem act_finite {F : Lift E} (h : F.forward K)
    {x y : E} {a b : c.W} (hx : c.change.act (some x) = some a.val)
    (hy : c.change.act (some y) = some b.val) (e : F.act (some x) = some y) :
    (c.inChart h).act (some a) = some b := by
  let p : sphere (hull K) := ⟨some x,c.patch_source hx⟩
  have px : c.points p = some a := insert_inj _ ((c.points_apply p).trans hx)
  rw [←px,c.inChart_act]
  apply insert_inj
  rw [c.points_apply]
  exact (congrArg c.change.act e).trans hy

theorem inChart_lands (q : Core Ω f) (r : c.Regular Ω) (h : ∀ i, (f i).forward K) (i : A) :
    (c.family f h i).lands (c.patch (interior Ω)) (c.patch q.I) := by
  rintro x ⟨a,ha,e⟩
  obtain ⟨b,hb,t⟩ := q.lands i _ (interior_subset ha)
  have s := ((f i).mem_sphere _ _).mpr (c.patch_source e)
  rw [(f i).span_onto (h i),t] at s
  let y : c.W := ⟨_,c.on_plane s (r _ (q.inside hb))⟩
  have u : c.change.act (some b) = some y.val := c.change.finite (r _ (q.inside hb))
  exact ⟨y,⟨b,hb,u⟩,c.act_finite (h i) e u t⟩

theorem flat_core (q : Core Ω f) (r : c.Regular Ω) (h : ∀ i, (f i).forward K)
    (rich : Rich K) (sub : K ⊆ q.I) : Nonempty (Core (c.patch (interior Ω)) (c.family f h)) := by
  letI : Nontrivial c.W := Module.nontrivial_of_finrank_pos (c.rank_pos rich)
  have compact := c.compact_patch (r.sub q.inside) q.compact
  have a := c.patch_mono q.interior
  obtain ⟨U,hU,⟨u⟩⟩ := collar_exists (c.open_patch isOpen_interior) compact a
  obtain ⟨x,hx⟩ := rich.1
  have b := c.embed_action (r.sub (sub.trans q.inside)) ⟨x,hx⟩
  exact ⟨⟨_,_,compact,⟨_,x,sub hx,b⟩,hU,u,c.inChart_lands q r h⟩⟩
end Chart

end CutOverlaps.Lorentz
end

/-! Exact intrinsic labels in the original alphabet are precisely
the full products of the conjugated family, simultaneously at every
length. The entire stationary product entropy rate is preserved. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

namespace Chart
variable [FiniteDimensional ℝ E] (c : Chart K) (h : ∀ i, (f i).forward K)

theorem conjugate (n : ℕ) (w : Path A) (x : sphere (hull K)) :
    (multiply (c.family f h) n w).act (c.points x) =
      c.points (multiply (intrinsic f h) n w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [multiply,Lift.act_mul,family,c.inChart_act,ih]
    rfl

theorem full_conjugate (n : ℕ) (w : Path A) (x : sphere (hull K)) :
    multiply (ambient (c.family f h)) n w (c.points x) =
      c.points (multiply (intrinsic f h) n w x) := by
  rw [ambient_read,c.conjugate]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem label_eq (n : ℕ) :
    productLabel (ambient (c.family f h)) n = productLabel (intrinsic f h) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,product_eq]
  constructor
  · intro e
    funext z
    apply c.points.injective
    rw [←c.full_conjugate h n y,←c.full_conjugate h n x,e]
  intro e
  funext z
  obtain ⟨z,rfl⟩ := c.points.surjective z
  rw [c.full_conjugate,c.full_conjugate,e]

theorem rate (p : Process A) :
    rateOf (ambient (c.family f h)) p = rateOf (intrinsic f h) p := by
  apply tendsto_nhds_unique (rate_limit _ _)
  simp only [c.label_eq]
  exact rate_limit _ _
end Chart

end CutOverlaps.Lorentz
end

/-! Compatibility of the two coding maps along every path and
equality of the corresponding attractors. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

namespace Chart
variable [FiniteDimensional ℝ E] (c : Chart K) (h : ∀ i, (f i).forward K)
variable (q : Core Ω f) (ho : o ∈ Ω) (eq : K = range (Core.point f o))
variable {D : Set c.W} (t : Core D (c.family f h)) {a : c.W} (ha : a ∈ D)

def addr (eq : K = range (Core.point f o)) (w : Path A) : K :=
  ⟨Core.point f o w, by rw [eq]; exact mem_range_self _⟩

include q ho eq t ha in
theorem coding (r : c.Regular K) (sub : c.patch K ⊆ D) (w : Path A) :
    Core.point (c.family f h) a w = c.embed r (addr eq w) := by
  let u := fun v => c.embed r (addr eq v)
  have hu (v : Path A) : u v ∈ D := sub (by rw [c.patch_range r]; exact mem_range_self _)
  have step (n : ℕ) :
      evaluate (multiply (c.family f h) n w).act (u (shift n w)) = u w := by
    let z := fun v => (⟨some (addr eq v).val,in_hull (addr eq v).property⟩ : sphere (hull K))
    have e : multiply (intrinsic f h) n w (z (shift n w)) = z w := by
      apply Subtype.ext
      rw [intrinsic_read]
      change (multiply f n w).act (some (Core.point f o (shift n w))) = some (Core.point f o w)
      rw [Lift.eval_eq _ (q.path_forward n w) (q.inside (q.member ho _)),q.prefix_point ho]
    have t₁ := c.conjugate h n w (z (shift n w))
    rw [e] at t₁
    have f₀ (v : Path A) : c.points (z v) = some (u v) := c.points_embed r _
    rw [f₀,f₀] at t₁
    rw [evaluate,t₁]
    rfl
  by_contra neq
  obtain ⟨n,small⟩ := (t.small.eventually (gt_mem_nhds (dist_pos.mpr neq))).exists
  have b := t.close_domain n w (t.inside (t.member ha (shift (n+1:ℕ) w))) (hu (shift (n+1:ℕ) w))
  rw [t.prefix_point ha,step] at b
  exact small.not_ge b

include q ho eq t ha in
theorem attractor_eq (r : c.Regular K) (sub : c.patch K ⊆ D) :
    range (Core.point (c.family f h) a) = range (c.embed r) := by
  apply Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,(c.coding h q ho eq t ha r sub w).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,hw⟩ := (eq ▸ x.property : x.val ∈ range (Core.point f o))
  exact ⟨w,(c.coding h q ho eq t ha r sub w).trans (congrArg _ (Subtype.ext hw))⟩
end Chart

end CutOverlaps.Lorentz
end

/-! Exact coboundary of logarithmic scales and equality of Lyapunov
exponents for the original stationary process. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

open MeasureTheory
namespace Chart
variable [FiniteDimensional ℝ E] (c : Chart K) (h : ∀ i, (f i).forward K)
variable (q : Core Ω f) (ho : o ∈ Ω) (eq : K = range (Core.point f o))
variable {D : Set c.W} (t : Core D (c.family f h)) {a : c.W} (ha : a ∈ D)

def potential (f : A → Lift E) (o : E) (w : Path A) :=
  bits (c.change.scale (some (Core.point f o w)))

include q ho eq t ha in
theorem coboundary (r : c.Regular K) (sub : c.patch K ⊆ D) (w : Path A) :
    Core.speed (c.family f h) a w + c.potential f o (shift 1 w) =
      Core.speed f o w + c.potential f o w := by
  let z := Core.point f o (shift 1 w)
  have step : (f (w 0)).act (some z) = some (Core.point f o w) := by
    change (f (w 0)).act (some (Core.point f o _)) = _
    rw [Lift.eval_eq _ (q.acts _) (q.member ho _),q.step_point ho]
  have x : z ∈ K := by rw [eq]; exact mem_range_self _
  have g := c.inChart_scale (h (w 0)) ⟨some z,in_hull x⟩
  rw [c.points_embed r ⟨z,x⟩] at g
  change (c.inChart (h (w 0))).scale _ * c.change.scale (some z) =
    (f (w 0)).scale (some z) * c.change.scale ((f (w 0)).act (some z)) at g
  rw [step] at g
  rw [Core.speed,c.coding h q ho eq t ha r sub,potential,Core.speed,potential,
    ←log_product (Lift.scale_pos ..) (Lift.scale_pos ..),
    ←log_product (Lift.scale_pos ..) (Lift.scale_pos ..)]
  exact congrArg bits g

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

include q ho eq in
theorem integrable_potential (r : c.Regular K) (p : Process A) :
    Integrable (c.potential f o) p.law := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have k (w : Path A) : Core.point f o w ∈ K := by rw [eq]; exact mem_range_self _
  have m : Measurable c.change.den :=
    (continuous_iff_continuousAt.mpr fun x => (c.change.den_smooth x).continuousAt).measurable
  have meas : Measurable (c.potential f o) := by
    convert (m.comp (q.point_measurable ho)).inv.log.neg.div_const (Real.log 2) using 1
    funext w
    change bits (c.change.scale _) = bits ((c.change.den _)⁻¹)
    rw [c.change.den_eq (c.change.finite (r _ (k w)))]
    rfl
  have cont : ContinuousOn (fun x => c.change.scale (some x)) K :=
    fun _ hx => (c.change.scale_cont (r _ hx)).continuousWithinAt
  have d : ContinuousOn (fun x => bits (c.change.scale (some x))) K :=
    (cont.log fun _ _ => (c.change.scale_pos _).ne').neg.div_const _
  have compact : IsCompact K := by rw [eq]; exact q.compact_range ho
  obtain ⟨M,bd⟩ := isBounded_iff_forall_norm_le.mp (compact.image_of_continuousOn d).isBounded
  exact Integrable.of_bound meas.aestronglyMeasurable M <| ae_of_all _ fun w =>
    bd _ (mem_image_of_mem _ (k w))

include q ho eq t ha in
theorem exponent_eq (r : c.Regular K) (sub : c.patch K ⊆ D) (p : Process A) :
    Core.exponent (c.family f h) a p = Core.exponent f o p := by
  have hi := c.integrable_potential q ho eq r p
  have st : Integrable (fun w => c.potential f o (shift 1 w)) p.law :=
    (shift_preserving p 1).integrable_comp_of_integrable hi
  have e := congrArg (fun u : Path A → ℝ => ∫ w, u w ∂p.law)
    (funext (c.coboundary h q ho eq t ha r sub))
  dsimp only at e
  rw [integral_add (t.speed_integrable ha p) st,integral_add (q.speed_integrable ho p) hi,
    mean_preserved (shift_preserving p 1) hi] at e
  exact add_right_cancel e
end Chart

end CutOverlaps.Lorentz
end

/-! The measure case of §6.5 reduces to the full-span measure formula
in arbitrary dimension. Both entropy and Lyapunov exponent use the
original stationary law throughout. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

open MeasureTheory
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Core.reduce_measure (q : Core Ω f) (ho : o ∈ Ω) (eq : K = range (point f o))
    (moves : ¬∃ x : Option E, ∀ i, (f i).act x = x) (h : ∀ i, (f i).forward K)
    (p : Process A)
    (full : ∀ (W : Submodule ℝ E) (_ : Nontrivial W) (g : A → Lift W) (D : Set W),
      Core D g → ∀ a ∈ D, hull (range (point g a)) = ⊤ →
      (¬∃ x : Option W, ∀ i, (g i).act x = x) →
      Ball.Exact (p.law.map (point g a))
        (min (finrank ℝ W : ℝ) (rateOf (ambient g) p / exponent g a p))) :
    Ball.Hausdorff (p.law.map (point f o))
      (min (dimension K : ℝ) (rateOf (intrinsic f h) p / exponent f o p)) := by
  have rich := q.rich ho eq moves
  have inside : K ⊆ q.I := by rw [eq]; exact q.range_inside ho
  have compact : IsCompact K := by rw [eq]; exact q.compact_range ho
  obtain ⟨c,reg⟩ := q.chart ho eq moves
  have r := reg.sub (inside.trans q.inside)
  obtain ⟨t⟩ := c.flat_core q reg h rich inside
  obtain ⟨x,hx⟩ := rich.1
  let a := c.embed r ⟨x,hx⟩
  have sub := c.patch_mono (inside.trans q.interior)
  have ha : a ∈ c.patch (_root_.interior Ω) := sub ⟨x,hx,c.embed_action r ⟨x,hx⟩⟩
  letI : Nontrivial c.W := Module.nontrivial_of_finrank_pos (c.rank_pos rich)
  letI bo : BorelSpace c.W := inferInstanceAs (BorelSpace {x : E // x ∈ c.W})
  letI : Nontrivial E := has_points (q.infinite ho
    (by rintro ⟨x,_,e⟩; exact moves ⟨some x,e⟩))
  have span : hull (range (point (c.family f h) a)) = ⊤ := by
    rw [c.attractor_eq h q ho eq t ha r sub]
    exact c.flat_span r
  have d := full c.W inferInstance _ _ t a ha span (c.family_moves h moves)
  rw [c.dimension_eq,c.rate,c.exponent_eq h q ho eq t ha r sub] at d
  obtain ⟨C,D,l,u⟩ := c.bilipschitz r rich.1 compact
  let M := (C:ℝ) + D + 1
  have pos : 0 < M := by dsimp only [M]; positivity
  have mt : Measurable (point (c.family f h) a) := by
    exact @Core.point_measurable _ _ _ _ _ _ _ t _ ha _ _ _ _ bo
  apply @Curve.transport _ _ _ _ bo inferInstance _ _ inferInstance inferInstance
    _ _ _ inferInstance _ _ mt (q.point_measurable ho) M pos _ _ _ _ d
  · intro x y
    rw [c.coding h q ho eq t ha r sub,c.coding h q ho eq t ha r sub]
    exact (u.le_mul_dist (Chart.addr eq y) (Chart.addr eq x)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [C.coe_nonneg]) dist_nonneg)
  · intro x y
    rw [c.coding h q ho eq t ha r sub,c.coding h q ho eq t ha r sub]
    exact (l.dist_le_mul (Chart.addr eq y) (Chart.addr eq x)).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [D.coe_nonneg]) dist_nonneg)
  have rate : 0 ≤ rateOf (intrinsic f h) p := by
    apply ge_of_tendsto' (rate_limit _ _)
    exact fun n => div_nonneg (Cells.entropy_nonneg p.law MeasurableSet.univ _ _) (by positivity)
  exact le_min (Nat.cast_nonneg _) (div_nonneg rate (q.positive ho p).le)

end CutOverlaps.Lorentz
end
