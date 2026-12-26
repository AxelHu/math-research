import CutOverlaps.ConformalPrefixSource
import CutOverlaps.ConformalSimilarities

/-! The weight at an exterior fixed point is the reciprocal of the expanding weight at the attracting point. This also treats an exterior point already at infinity. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

theorem exterior_weight [FiniteDimensional ℝ E] (q : Core Ω f) (ho : o ∈ Ω)
    (outside : ζ ∉ some '' Ω) (i : A) (fix : (f i).act ζ = ζ) :
    (f i).weight ζ < 1 := by
  obtain ⟨x,hx,e⟩ := q.fixed ho i
  have hx' := q.range_inside ho hx
  have ne : some x ≠ ζ := fun h => outside ⟨x,q.inside hx',h⟩
  have grow := q.growth hx' e
  have pair_eq := (f i).rays (some x) ζ
  rw [e,fix] at pair_eq
  have one : (f i).weight (some x) * (f i).weight ζ = 1 := by
    exact mul_right_cancel₀ (negative ne).ne (pair_eq.trans (one_mul _).symm)
  rw [←inv_eq_of_mul_eq_one_right one]
  exact inv_lt_one_of_one_lt₀ grow

variable {C G : Lift E}

theorem away (pole : C.act ζ = none) (x : E) (ne : some x ≠ ζ) : C.den x ≠ 0 := by
  apply C.den_nonzero.mpr
  rw [←pole]
  exact C.act.injective.ne ne

theorem conjugate (pole : C.act ζ = none) (fix : G.act ζ = ζ) :
    ∃ H : Lift E, H.act none = none ∧ H.weight none = G.weight ζ ∧
      ∀ x, C.act (G.act x) = H.act (C.act x) := by
  let H := C * G * C⁻¹
  have same : H * C = C * G := inv_mul_cancel_right _ _
  have eq (x) : C.act (G.act x) = H.act (C.act x) := by
    rw [←Lift.act_mul,←Lift.act_mul,same]
  refine ⟨H,by rw [←pole,←eq,fix],?_,eq⟩
  have weight := congrArg (fun T : Lift E => T.weight ζ) same
  dsimp only at weight
  rw [H.weight_mul C,C.weight_mul G,pole,fix] at weight
  exact mul_left_cancel₀ (C.pos ζ).ne' (weight.trans (mul_comm _ _))

theorem similarity_at_infty (fix : G.act none = none) :
    (∀ x y, dist (G.value x) (G.value y) = G.weight none * dist x y) ∧
      ∀ w, G.act w = Option.map G.value w := by
  have finite (x : E) := G.finite (away fix x (by simp))
  refine ⟨fun x y => G.similarity fix (finite x) (finite y),?_⟩
  rintro (_|x)
  · exact fix
  · exact finite x

end Exterior

end CutOverlaps.Lorentz
end

/-! The two alternatives for a common fixed point. The similarity relation holds on the full compactification, including the point at infinity. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

structure Relocation (Ω : Set E) (g : A → Option E → Option E) (ζ : Option E) where
  C : Lift E
  F : A → E → E
  r : A → ℝ
  outside : ζ ∉ some '' Ω
  pole : C.act ζ = none
  ratios : Ratios F r
  commute : ∀ i x, C.act (g i x) = Option.map (F i) (C.act x)

namespace Relocation
variable (c : Relocation Ω g ζ)

theorem regular {x : E} (hx : x ∈ Ω) : c.C.den x ≠ 0 :=
  away c.pole x (fun e => c.outside ⟨x,hx,e⟩)

theorem acts (i : A) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (e : g i (some x) = some y) : c.F i (c.C.value x) = c.C.value y := by
  have h := c.commute i (some x)
  rw [e,c.C.finite (c.regular hx),c.C.finite (c.regular hy)] at h
  exact Option.some.inj h.symm

end Relocation
end Exterior

open Exterior
namespace OpenFamily
variable {Ω : Set E} {o : E} {ζ : Option E} {g : A → Option E → Option E}
variable [FiniteDimensional ℝ E] [Nontrivial E] [Finite A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

theorem common_inside [Nonempty A] {x : E} (hx : x ∈ Ω)
    (fix : ∀ i, g i (some x) = some x) : attractor g o = {x} := by
  symm
  apply family.unique ho isClosed_singleton (singleton_nonempty x) (singleton_subset_iff.mpr hx)
  have h (i : A) : evaluate (g i) x = x := by simp [evaluate,fix i]
  simp [h]

theorem relocate (outside : ζ ∉ some '' Ω) (fix : ∀ i, g i ζ = ζ) :
    Nonempty (Relocation Ω g ζ) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  obtain ⟨C,moved⟩ := pole ζ
  have fixed (i) : (f i).act ζ = ζ := by rw [eq i,fix]
  choose H at_inf weight acts using (fun i => Exterior.conjugate moved (fixed i))
  refine ⟨⟨C,fun i => (H i).value,fun i => (H i).weight none,outside,moved,
    ⟨fun i => (H i).pos _,fun i => ?_,fun i => (similarity_at_infty (at_inf i)).1⟩,?_⟩⟩
  · rw [weight i]
    exact exterior_weight q ho outside i (fixed i)
  intro i x
  rw [←eq i,acts]
  exact (similarity_at_infty (at_inf i)).2 _

theorem common_outside [Nonempty A] (multi : ¬(attractor g o).Subsingleton)
    (fix : ∀ i, g i ζ = ζ) : ζ ∉ some '' Ω := by
  rintro ⟨x,hx,rfl⟩
  exact multi (by rw [family.common_inside ho hx fix]; exact subsingleton_singleton)

end OpenFamily

end CutOverlaps.Lorentz
end

/-! A Lipschitz image changes the grid power sum by a bounded factor at each real scale, independent of the probability law. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

open Spectrum
variable {L : Set E} {X : Type*} [MeasurableSpace X] {d : ℕ}
variable (e : Spectrum.Axes E d) (hK : IsCompact K) (hL : IsCompact L)
variable (μ : Measure X) [IsProbabilityMeasure μ] (U V : X → E)
variable {q M : ℝ}

theorem compare_energy (uK : ∀ x, U x ∈ K)
    (hm : 0 < M) (lip : ∀ x y, dist (V x) (V y) ≤ M * dist (U x) (U y))
    (hq : 0 < q) (sq : q ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ,
      energyGrid e hL μ V q t ≤ B * energyGrid e hK μ U q t := by
  let C := M * (‖e.symm.toContinuousLinearMap‖ + 1)
  let N := (neighbours e C).card
  have Npos : 0 < N := Finset.card_pos.mpr (offsets_live _)
  refine ⟨N,Nat.cast_pos.mpr Npos,fun t => ?_⟩
  let I := ↥(labels e hK t)
  let R : Tag d → I → Prop := fun z i =>
    ∃ x, tag e t (U x) = i.val ∧ tag e t (V x) = z
  let A (i : I) := {x | tag e t (U x) = i.val}
  have bound (i : I) : ((labels e hL t).filter fun z => R z i).card ≤ N := by
    by_cases live : ∃ x, tag e t (U x) = i.val
    · obtain ⟨x,hx⟩ := live
      refine le_trans (Finset.card_le_card ?_) (near_size e C (tag e t (V x)))
      intro z hz
      obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hz).2
      apply nearby
      rw [show C * mesh t = M * ((‖e.symm.toContinuousLinearMap‖ + 1) * mesh t) from
        mul_assoc _ _ _]
      exact (lip y x).trans (mul_le_mul_of_nonneg_left (same_tag e (hy.trans hx.symm)) hm.le)
    suffices (labels e hL t).filter (fun z => R z i) = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨x,hx,_⟩ := (Finset.mem_filter.mp hz).2
    exact live ⟨x,hx⟩
  have cover (x : X) : ∃ i, x ∈ A i ∧ R (tag e t (V x)) i :=
    ⟨⟨_,labelled e hK (uK x) t⟩,rfl,x,rfl,rfl⟩
  have cmp := charge_cover (labels e hL t) μ (fun x => tag e t (V x)) A R N bound cover
    hq sq 1 zero_le_one (fun i => cell e μ U t i.val ^ q)
    (fun _ => Real.rpow_nonneg measureReal_nonneg _) (fun _ _ _ => (mul_one _).le)
  rw [mul_one] at cmp
  unfold energyGrid
  rw [←Finset.sum_coe_sort (labels e hK t)]
  exact cmp

end Exterior

end CutOverlaps.Lorentz
end

/-! The Rényi spectra have equal limits under a bi-Lipschitz change on the support. The comparison uses all positive real scales. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

open Spectrum
variable {L : Set E} {X : Type*} [MeasurableSpace X] {d : ℕ}
variable (e : Spectrum.Axes E d) (hK : IsCompact K) (hL : IsCompact L)
variable (μ : Measure X) [IsProbabilityMeasure μ] (U V : X → E)
variable {q M : ℝ}

variable (uK : ∀ x, U x ∈ K) (vL : ∀ x, V x ∈ L) (hm : 0 < M)
    (up : ∀ x y, dist (V x) (V y) ≤ M * dist (U x) (U y))
    (down : ∀ x y, dist (U x) (U y) ≤ M * dist (V x) (V y))
    (hq : 0 < q) (sq : q < 1)

include uK vL hm up hq sq

theorem compare_renyi : ∃ C : ℝ, ∀ t : ℝ,
    renyi e hL μ V q t ≤ renyi e hK μ U q t + C := by
  obtain ⟨B,hB,b⟩ := compare_energy e hK hL μ U V uK hm up hq sq.le
  refine ⟨-bits B / (1-q),fun t => ?_⟩
  have pu := one_pos.trans_le (energy_ge e hK μ U uK hq sq.le t)
  have pv := one_pos.trans_le (energy_ge e hL μ V vL hq sq.le t)
  have log := (unit_cost pv (mul_pos hB pu)).mp (b t)
  rw [bits_mul hB pu] at log
  rw [renyi,renyi,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [log]) (sub_pos.mpr sq).le

include down in
theorem transfer_spectrum {b : ℝ} (lim : Tendsto (spectrum e hK μ U q) atTop (𝓝 b)) :
    Tendsto (spectrum e hL μ V q) atTop (𝓝 b) := by
  obtain ⟨C,hC⟩ := compare_renyi e hK hL μ U V uK vL hm up hq sq
  obtain ⟨D,hD⟩ := compare_renyi e hL hK μ V U vL uK hm down hq sq
  have low := lim.sub ((tendsto_id (α := ℝ)).const_div_atTop D)
  have high := lim.add ((tendsto_id (α := ℝ)).const_div_atTop C)
  rw [sub_zero] at low
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change renyi e hK μ U q t / t - D / t ≤ renyi e hL μ V q t / t
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (hD t)) ht.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change renyi e hL μ V q t / t ≤ renyi e hK μ U q t / t + C / t
  rw [←add_div]
  exact div_le_div_of_nonneg_right (hC t) ht.le

end Exterior

end CutOverlaps.Lorentz
end

/-! Both the original stationary coding and the one-sided grid coding give the intended points under the change of coordinates. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

namespace Relocation
variable (c : Relocation Ω g ζ)

def image (o : E) := c.C.value '' attractor g o

def moved (o : E) := c.C.value ∘ code g o

def output (o : E) := c.C.value ∘ oneCode g o

theorem range_moved : range (c.moved o) = c.image o := by
  rw [moved,Set.range_comp]
  rfl

variable [Nontrivial E] [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

theorem compact : IsCompact (c.image o) := by
  have h := family.solution ho
  exact h.2.1.image_of_continuousOn (fun _ hx =>
    (c.C.value_smooth (c.regular (h.2.2.1 hx))).continuousAt.continuousWithinAt)

theorem stable : Stable (c.image o) c.F c.r := by
  have h := family.solution ho
  refine ⟨c.ratios,c.compact family ho,h.1.image _,?_⟩
  rintro i _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := family.forward ho i (mem_image_of_mem some hx)
  exact ⟨y,hy,(c.acts i (h.2.2.1 hx) (h.2.2.1 hy) e.symm).symm⟩

omit [Nonempty A] in
theorem coded : Coded (c.image o) c.F (c.moved o) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  have sub := (q.range_inside ho).trans q.inside
  refine ⟨fun w => mem_image_of_mem _ (mem_range_self w),fun w => ?_⟩
  simp only [moved,Function.comp_apply,code_eq eq]
  apply (c.acts _ (sub (mem_range_self _)) (sub (mem_range_self _)) _).symm
  rw [←eq _,Lift.eval_eq _ (q.acts _) (q.member ho _),q.step_point ho]

theorem system : Spectrum.Prefix.System (c.image o) c.F c.r (c.output o) := by
  let s := c.stable family ho
  let t := c.coded family ho
  refine ⟨s.compact,s.live,s.pos,s.small,s.forward,fun i x _ y _ => s.dist_eq i x y,?_,?_⟩
  · rw [←c.range_moved]
    apply Set.Subset.antisymm
    · rintro _ ⟨w,rfl⟩
      refine ⟨fun n => w n,s.agree t ?_⟩
      intro j
      simp [Distinct.Source.stream]
    exact range_comp_subset_range Distinct.Source.stream (c.moved o)
  intro x
  change c.moved o (Distinct.Source.stream x) =
    c.F (x 0) (c.moved o (Distinct.Source.stream fun n => x (n+1)))
  rw [t.step]
  exact congrArg (c.F (x 0)) (s.agree t (by
    intro j
    simp [Distinct.Source.stream,shift]))

end Relocation
end Exterior

end CutOverlaps.Lorentz
end

/-! A Lipschitz bound on a compactum suffices for its upper covering dimension. The covers retain centres in the set. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

open DistinctPressure.Pressure.Covers Metric
open scoped NNReal

omit [InnerProductSpace ℝ E] in
theorem box_lipschitz (T : E → E) {M : ℝ} (pos : 0 < M)
    (h : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ M * dist x y) :
    upperBox (T '' K) ≤ upperBox K := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun base => upper_le _ hs ?_
  obtain ⟨Z,hZ⟩ := base
  refine ⟨Z*(1+M)^s,fun r p l => ?_⟩
  have mp : 0 < 1+M := by positivity
  let R : ℝ≥0 := ⟨r/(1+M:ℝ),by positivity⟩
  have rp : 0 < (R:ℝ) := div_pos p mp
  have eq : (R:ℝ)*(1+M) = r := div_mul_cancel₀ _ mp.ne'
  have rl : (R:ℝ) < 1 := (div_lt_one mp).mpr (by linarith)
  obtain ⟨m,bound,cost⟩ := hZ R rp rl
  obtain ⟨W,sub,_,cover,size⟩ := exists_set_encard_eq_coveringNumber
    (ne_of_lt (bound.trans_lt (ENat.coe_lt_top _)))
  have target : IsCover r (T '' K) (T '' W) := by
    apply IsCover.of_subset_iUnion_closedBall
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (cover.subset_iUnion_closedBall hx)
    apply mem_iUnion₂.mpr
    refine ⟨T y,mem_image_of_mem T hy,mem_closedBall.mpr ((h x hx y (sub hy)).trans ?_)⟩
    linarith [mul_le_mul_of_nonneg_left (mem_closedBall.mp near) pos.le]
  refine ⟨m,(target.coveringNumber_le_encard (image_mono sub)).trans
    ((encard_image_le T W).trans (size.le.trans bound)),?_⟩
  rw [←eq,Real.mul_rpow rp.le mp.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (by positivity)

end Exterior

end CutOverlaps.Lorentz
end

/-! Uniform two-sided distance control on the actual attractor, without extending the chart through its pole. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

namespace Relocation
variable (c : Relocation Ω g ζ)

theorem left_inverse {x : E} (hx : x ∈ Ω) : (c.C⁻¹).value (c.C.value x) = x := by
  apply Lift.value_eq
  rw [←c.C.finite (c.regular hx),←Lift.act_mul,inv_mul_cancel]
  rfl

variable [Nontrivial E] [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

theorem undo : (c.C⁻¹).value '' c.image o = attractor g o := by
  have sub := (family.solution ho).2.2.1
  rw [image,image_image]
  exact image_congr (fun x hx => c.left_inverse (sub hx)) |>.trans (image_id _)

theorem both :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ attractor g o, ∀ y ∈ attractor g o,
      dist (c.C.value x) (c.C.value y) ≤ M * dist x y ∧
      dist x y ≤ M * dist (c.C.value x) (c.C.value y) := by
  obtain ⟨live,compact,sub,_⟩ := family.solution ho
  obtain ⟨a,b,ha,hb,h⟩ := c.C.window live compact (fun _ hx => c.regular (sub hx))
  refine ⟨a⁻¹+b,by positivity,fun x hx y hy => ?_⟩
  have d := c.C.distance (c.C.finite (c.regular (sub hx))) (c.C.finite (c.regular (sub hy)))
  constructor
  · refine le_trans (b := b * dist x y) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dist_nonneg)
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg hb.le dist_nonneg)).mp
    rw [d,mul_pow,sq b]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (h x hx).2 (h y hy).2 (c.C.scale_pos _).le hb.le) (sq_nonneg _)
  refine le_trans (b := a⁻¹ * dist (c.C.value x) (c.C.value y)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) dist_nonneg)
  rw [le_inv_mul_iff₀ ha]
  apply (sq_le_sq₀ (mul_nonneg ha.le dist_nonneg) dist_nonneg).mp
  rw [d,mul_pow,sq a]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h x hx).1 (h y hy).1 ha.le (c.C.scale_pos _).le) (sq_nonneg _)

end Relocation
end Exterior

end CutOverlaps.Lorentz
end

/-! Return the exact measure formula and all four set dimensions to the original compactum using only estimates on it. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

namespace Relocation
variable (c : Relocation Ω g ζ)

open DistinctPressure.Pressure.Covers

variable [Nontrivial E] [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

theorem pull_dimensions {D : ℝ} (nn : 0 ≤ D) (given : Distinct.Dimensions (c.image o) D) :
    Distinct.Dimensions (attractor g o) D := by
  obtain ⟨M,pos,bounds⟩ := c.both family ho
  have fwd : LipschitzOnWith ⟨M,pos.le⟩ c.C.value (attractor g o) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (bounds x hx y hy).1)
  have low : ENNReal.ofReal D ≤ dimH (attractor g o) :=
    given.1.1.symm.trans_le fwd.dimH_image_le
  have up : upperBox (attractor g o) ≤ ENNReal.ofReal D := by
    have inv : upperBox ((c.C⁻¹).value '' c.image o) ≤ upperBox (c.image o) := by
      apply box_lipschitz _ pos
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have sub := (family.solution ho).2.2.1
      rw [c.left_inverse (sub hx),c.left_inverse (sub hy)]
      exact (bounds x hx y hy).2
    rw [c.undo family ho] at inv
    exact inv.trans_eq given.1.2.2.2
  have l := low.trans (dimH_le_lower _)
  refine ⟨⟨le_antisymm ((dimH_le_lower _).trans ((lower_le_upper _).trans up)) low,
    le_antisymm ((packing_le_upper _).trans up) (low.trans (dimH_le_packing _)),
    le_antisymm ((lower_le_upper _).trans up) l,
    le_antisymm up (l.trans (lower_le_upper _))⟩,?_⟩
  exact quotient_limit (family.solution ho).1 nn l up

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem stationary (z : Stage c.F c.r (c.moved o)) (p : Process A) (hp : p.Positive) :
    z.Minimum p (z.value p) ∧ Ball.Hausdorff (p.law.map (code g o)) (z.value p) := by
  obtain ⟨meas,m,dim⟩ := z.stationary (c.stable family ho) (c.coded family ho) p hp
  have orig : Measurable (code g o) := by
    obtain ⟨f,eq,⟨q⟩⟩ := family.realize
    rw [code_eq eq]
    exact q.point_measurable ho
  obtain ⟨M,pos,h⟩ := c.both family ho
  refine ⟨m,Curve.transport meas orig pos ?_ ?_ m.nonneg dim.pointwise⟩
  · exact fun x y => (h _ (mem_range_self y) _ (mem_range_self x)).2
  · exact fun x y => (h _ (mem_range_self y) _ (mem_range_self x)).1

end Relocation
end Exterior

end CutOverlaps.Lorentz
end

/-! The low-order grid spectrum of the one-sided original word law has the same limit as its relocated counterpart. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

namespace Relocation
variable (c : Relocation Ω g ζ)

open Spectrum

variable [Nontrivial E] [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
variable (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family ho

variable [MeasurableSpace A]
variable (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] {q b : ℝ} {d : ℕ}

theorem pull_spectrum (e : Spectrum.Axes E d) (hq : 0 < q) (sq : q < 1)
    (lim : Tendsto (spectrum e (c.compact family ho) ρ (c.output o) q) atTop (𝓝 b)) :
    Tendsto (spectrum e (family.solution ho).2.1 ρ (oneCode g o) q) atTop (𝓝 b) := by
  have inside (x : ℕ → A) : oneCode g o x ∈ attractor g o := mem_range_self _
  obtain ⟨M,pos,h⟩ := c.both family ho
  apply transfer_spectrum e (c.compact family ho) (family.solution ho).2.1 ρ (c.output o)
    (oneCode g o) (fun x => mem_image_of_mem _ (inside x)) inside pos _ _ hq sq lim
  · exact fun x y => (h _ (inside x) _ (inside y)).2
  · exact fun x y => (h _ (inside x) _ (inside y)).1

theorem pull_grid (e : Spectrum.Axes E d) (hq : 0 < q) (sq : q < 1)
    (lim : Tendsto (spectrum e (c.compact family ho) ρ (c.output o) q) atTop (𝓝 b)) :
    Tendsto (fun t : ℝ =>
      (1-q)⁻¹ * (Real.log (∑ z ∈ labels e (family.solution ho).2.1 t,
        (ρ.real {x | tag e t (oneCode g o x) = z})^q) / Real.log 2) / t)
      atTop (𝓝 b) :=
  (c.pull_spectrum family ho ρ e hq sq lim).congr
    fun t => congrArg (· / t) (renyi_eq e _ ρ _ q t)

end Relocation
end Exterior

end CutOverlaps.Lorentz
end
