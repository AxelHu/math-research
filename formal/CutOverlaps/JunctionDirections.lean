import CutOverlaps.JunctionDeletion

/-! A quantitative reconstruction bound for a pair of projections and
an exact scalar coordinate for one lost line. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

theorem recover (l : W ≤ V) (hu : ‖v‖ ≤ 1) (pa : 0 < a)
    (angle : a ≤ ‖proj V v‖) (z : E) :
    ‖proj W z‖ ≤ ‖proj (plus W v) z‖ +
      (‖proj V z‖ + ‖proj (plus W v) z‖) / a := by
  let y := proj (plus W v) z
  obtain ⟨w,hw,u,hv,e⟩ := Submodule.mem_sup.mp (along (plus W v) z)
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have c : z = y + (w + r • v) := by rw [e]; unfold y; abel
  have f : proj W z = proj W y + r • proj W v := by
    conv_lhs => rw [c,map_add,map_add,map_smul,projection_kill.mpr hw,zero_add]
  have b : r • proj V v = proj V z - proj V y := by
    rw [←map_sub,show z-y = _ from e.symm,map_add,map_smul,projection_kill.mpr (l hw),zero_add]
  have m : |r| ≤ (‖proj V z‖ + ‖y‖) / a := by
    apply (le_div_iff₀ pa).mpr
    calc
      |r| * a ≤ |r| * ‖proj V v‖ := by gcongr
      _ = ‖proj V z - proj V y‖ := by rw [←b,norm_smul,Real.norm_eq_abs]
      _ ≤ ‖proj V z‖ + ‖y‖ := (norm_sub_le _ _).trans
        (add_le_add le_rfl (projection_bound _ _))
  rw [f]
  refine (norm_add_le _ _).trans (add_le_add (projection_bound _ _) (le_trans ?_ m))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ((projection_bound _ _).trans hu)

theorem recover_grid (l : W ≤ V) (hu : ‖v‖ ≤ 1) (pa : 0 < a)
    (angle : a ≤ ‖proj V v‖) (f : dist (proj V x) (proj V y) ≤ b)
    (g : dist (proj (plus W v) x) (proj (plus W v) y) ≤ b) :
    dist (proj W x) (proj W y) ≤ b + (b+b)/a := by
  simp only [dist_eq_norm,← map_sub] at f g ⊢
  exact (recover l hu pa angle _).trans (add_le_add g
    (div_le_div_of_nonneg_right (add_le_add f g) pa.le))

theorem recover_line (hv : v ∈ Wᗮ) (u : ‖v‖ = 1) (x : E) :
    proj W x = proj (plus W v) x + ⟪v,x⟫ • v := by
  rw [decompose,identity_on hv,u,one_pow,div_one,sub_add_cancel]

end Views

end CutOverlaps.History.Junction
end

/-! Projection losses in nats and a uniform grid ambiguity lemma.
All maps land in the ambient Euclidean grid. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]

def obs (V : Submodule ℝ E) (t : ℝ) :=
  Mesh.read (proj V).continuous.measurable t

def rate (μ : Measure E) (V : Submodule ℝ E) (t : ℝ) :=
  Mesh.H (μ.map (proj V)) t

def deficit (μ : Measure E) (W V : Submodule ℝ E) (t : ℝ) :=
  rate μ W t - rate μ V t

theorem rate_eq (μ : Measure E) (V : Submodule ℝ E) (t : ℝ) :
    rate μ V t = Report.H μ (obs V t) * Real.log 2 := by
  have e : MeasurePreserving (proj V) μ (μ.map (proj V)) :=
    ⟨(proj V).continuous.measurable,rfl⟩
  rw [rate,Mesh.H,←Report.h_pull e]
  rfl

omit [IsProbabilityMeasure μ] in
theorem bounded_map (bd : Mesh.Bounded μ R) (V : Submodule ℝ E) :
    Mesh.Bounded (μ.map (proj V)) R := by
  refine ⟨bd.1,(ae_map_iff (proj V).continuous.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr ?_⟩
  exact bd.2.mono fun x hx => (projection_bound V x).trans hx

theorem finite (bd : Mesh.Bounded μ R) (V : Submodule ℝ E) (t : ℝ) :
    Report.FiniteCost μ (obs V t) := by
  have e : MeasurePreserving (proj V) μ (μ.map (proj V)) :=
    ⟨(proj V).continuous.measurable,rfl⟩
  haveI : IsProbabilityMeasure (μ.map (proj V)) :=
    Measure.isProbabilityMeasure_map (proj V).continuous.measurable.aemeasurable
  exact cost_pull e (grid_bound bd.1 (bounded_map bd V).2 t).1

theorem in_cell (e : obs V t x = obs V t y) :
    dist (proj V x) (proj V y) ≤ 2*Mesh.width E*Real.exp (-t) := by
  have z := close t (proj V x)
  rw [show key t (proj V x) = key t (proj V y) from e] at z
  rw [two_mul,add_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add z (close _ _))

variable {I : Type*} [Countable I] {X : Report E I}

theorem ambiguity (c : FiniteCost μ X) (pa : 0 ≤ a)
    (h : ∀ x y, X x = X y → dist (proj V x) (proj V y) ≤ a * Real.exp (-t)) :
    Report.H μ (X.pair (obs V t)) * Real.log 2 ≤ Report.H μ X * Real.log 2 + overhead E a := by
  let P := fun i => if h : ∃ x, X x = i then proj V h.choose else 0
  have f (x : E) : dist (proj V x) (P (X x)) ≤ a * Real.exp 0 * Real.exp (-t) := by
    have e : ∃ y, X y = X x := ⟨x,rfl⟩
    rw [show P (X x) = proj V e.choose from dif_pos e,Real.exp_zero,mul_one]
    exact h _ _ e.choose_spec.symm
  have u := (error_price (proj V).continuous.measurable pa c P (fun _ => 0)
    (fun _ => le_rfl) (integrable_const _) (ae_of_all _ f)).2
  simpa only [integral_zero,mul_zero,add_zero] using u

theorem known (bd : Mesh.Bounded μ R) (l : W ≤ V) (t : ℝ) :
    Report.H μ ((obs W t).pair (obs V t)) * Real.log 2 ≤
      rate μ W t + overhead E (2*Mesh.width E) := by
  rw [rate_eq]
  exact ambiguity (finite bd W t) (mul_nonneg zero_le_two (Mesh.width_pos E).le)
    (fun x y e => (contracted l x y).trans (in_cell e))

end Views

end CutOverlaps.History.Junction
end

/-! Successive line losses add up to at most the loss of their span,
with an explicit angle-dependent bounded ambiguity. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]

def pairRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) :=
  2 * Mesh.width E + (2*Mesh.width E + 2*Mesh.width E) / a

def pairOverhead (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) :=
  overhead E (pairRadius E a) + 2 * overhead E (2 * Mesh.width E)

theorem union_bound (bd : Mesh.Bounded μ R) (l : W ≤ V) (hu : ‖v‖ ≤ 1) (pa : 0 < a)
    (angle : a ≤ ‖proj V v‖) (t : ℝ) :
    rate μ W t ≤ Report.H μ ((obs V t).pair (obs (plus W v) t)) * Real.log 2 +
      overhead E (pairRadius E a) := by
  have i := (combined (finite bd V t) (finite bd (plus W v) t)).1
  have z := (finer (Y := obs W t) (combined i (finite bd W t)).1
    (ae_of_all _ fun _ => ae_of_all _ fun _ e => congrArg Prod.snd e)).2
  have p : 0 ≤ pairRadius E a := by
    have h := Mesh.width_pos E
    unfold pairRadius
    positivity
  rw [rate_eq]
  apply (mul_le_mul_of_nonneg_right z log_two_pos.le).trans
  apply ambiguity i p
  intro x y e
  have ex : obs V t x = obs V t y := congrArg Prod.fst e
  have ey : obs (plus W v) t x = obs (plus W v) t y := congrArg Prod.snd e
  apply (recover_grid l hu pa angle (in_cell ex) (in_cell ey)).trans_eq
  unfold pairRadius
  ring

theorem submodular (bd : Mesh.Bounded μ R) (l : W ≤ V) (hu : ‖v‖ ≤ 1) (pa : 0 < a)
    (angle : a ≤ ‖proj V v‖) (t : ℝ) :
    deficit μ W V t + deficit μ W (plus W v) t ≤
      deficit μ W (plus V v) t + pairOverhead E a := by
  have h := Report.submodular (finite bd V t) (finite bd (plus W v) t)
    (finite bd (plus V v) t)
  have b := mul_le_mul_of_nonneg_right h log_two_pos.le
  rw [add_mul,add_mul,←rate_eq] at b
  have u := union_bound bd l hu pa angle t
  have e := known bd (below : V ≤ plus V v) t
  have f := known bd (into (l.trans below) added : plus W v ≤ plus V v) t
  unfold deficit pairOverhead
  linarith only [b,u,e,f]

end Views

end CutOverlaps.History.Junction
end

/-! The remaining line costs at most one scalar mesh observation,
uniformly in the line and in the law supported inside the given ball. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
namespace Views
open Similarities Mesh Report Module
variable {V W U J : Submodule ℝ E} {a b c t R : ℝ} {x y z v : E}

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]

def axisCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) :=
  overhead ℝ R + overhead E (Mesh.width E + Mesh.width ℝ)

theorem line_charge (bd : Mesh.Bounded μ R) (hv : v ∈ Wᗮ) (u : ‖v‖ = 1)
    (pt : 0 ≤ t) : deficit μ W (plus W v) t ≤ t + axisCost E R := by
  let f : E → ℝ := fun x => ⟪v,x⟫
  have mf : Measurable f := (innerSL ℝ v).continuous.measurable
  have e : MeasurePreserving f μ (μ.map f) := ⟨mf,rfl⟩
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map mf.aemeasurable
  have b : ∀ᵐ y ∂μ.map f, ‖y‖ ≤ R := by
    apply (ae_map_iff mf.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    filter_upwards [bd.2] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm v x).trans (by simpa [u] using hx)
  obtain ⟨i,h⟩ := grid_bound bd.1 b t
  let X := (obs (plus W v) t).pair (Mesh.read mf t)
  have k := combined (finite bd (plus W v) t) (cost_pull e i)
  have p := mul_le_mul_of_nonneg_right k.2 log_two_pos.le
  rw [add_mul,←rate_eq,Report.h_pull e] at p
  rw [Mesh.H,finrank_self,Nat.cast_one,one_mul,max_eq_left pt] at h
  let P := fun q : Mesh.Index E × Mesh.Index ℝ => center t q.1 + center t q.2 • v
  have c : ∀ᵐ y ∂μ, dist (proj W y) (P (X y)) ≤ (Mesh.width E + Mesh.width ℝ) *
      Real.exp (0:ℝ) * Real.exp (-t) := by
    filter_upwards with y
    rw [recover_line hv u,Real.exp_zero,mul_one,add_mul]
    apply (dist_add_add_le _ _ _ _).trans
    refine add_le_add (close _ _) ?_
    rw [dist_eq_norm,←sub_smul,norm_smul,u,mul_one,←dist_eq_norm]
    exact close _ _
  have z := (predicted (proj W).continuous.measurable
    (add_nonneg (Mesh.width_pos E).le (Mesh.width_pos ℝ).le)
    k.1 P (fun _ => 0) (fun _ => le_rfl) (integrable_const _) c).2
  simp only [integral_zero,mul_zero,add_zero] at z
  change Report.H μ (obs W t) * Real.log 2 ≤ _ at z
  rw [←rate_eq] at z
  unfold deficit axisCost
  linarith only [p,h,z]

end Views

end CutOverlaps.History.Junction
end

/-! Word rotations acting backwards on projected directions.
The normalization uses the exact product ratio. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report Views Module
open scoped RealInnerProductSpace

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

omit [FiniteDimensional ℝ E] in
theorem word_linear (S : Similarities A E) (w : List A) (x y : E) :
    (Trip.product S.f w).linear (x-y) = points S.f w x - points S.f w y := by
  rw [←Trip.product_apply,←Trip.product_apply]
  exact (Trip.product S.f w).toAffineMap.linearMap_vsub _ _

omit [FiniteDimensional ℝ E] in
theorem word_norm (S : Similarities A E) (w : List A) (x : E) :
    ‖(Trip.product S.f w).linear x‖ = Trip.factor S.ρ w * ‖x‖ := by
  have h := S.word_linear w x 0
  rw [sub_zero] at h
  rw [h,←dist_eq_norm,S.multiply,dist_zero_right]

omit [FiniteDimensional ℝ E] in
theorem unturn_norm (S : Similarities A E) (w : List A) (x : E) :
    ‖S.unturn w x‖ = ‖x‖ := by
  rw [unturn,norm_smul,Real.norm_of_nonneg (Trip.factor_pos S.pos _).le,
    ←S.word_norm,(Trip.product S.f w).linear.apply_symm_apply]

def inverseRotation (S : Similarities A E) (w : List A) : E →ₗᵢ[ℝ] E where
  toLinearMap := (Trip.factor S.ρ w) • (Trip.product S.f w).linear.symm.toLinearMap
  norm_map' := S.unturn_norm w

omit [FiniteDimensional ℝ E] in
theorem unturn_dist (S : Similarities A E) (w : List A) (x y : E) :
    dist (S.unturn w x) (S.unturn w y) = dist x y :=
  (S.inverseRotation w).isometry.dist_eq x y

omit [FiniteDimensional ℝ E] in
theorem unturn_nil (S : Similarities A E) (x : E) :
    S.unturn [] x = x := by simp [unturn,Trip.product,Trip.factor]

omit [FiniteDimensional ℝ E] in
theorem unturn_more (S : Similarities A E) (u w : List A) (x : E) :
    S.unturn (u ++ w) x = S.unturn w (S.unturn u x) := by
  have a : ∀ u : List A, Trip.product S.f (u ++ w) =
      (Trip.product S.f w).trans (Trip.product S.f u) := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih => rw [List.cons_append,Trip.product,ih]; rfl
  rw [unturn,unturn,unturn,S.factor_append,a,map_smul,smul_smul,mul_comm]
  rfl

omit [FiniteDimensional ℝ E] in
theorem unturn_mem (S : Similarities A E) (w : List A) (V : Submodule ℝ E) (x : E) :
    S.unturn w x ∈ V ↔ x ∈ planes S.f w V := by
  rw [unturn,Submodule.smul_mem_iff _ (Trip.factor_pos S.pos _).ne',←Trip.product_plane]
  change _ ↔ x ∈ V.map (Trip.product S.f w).linear.toLinearMap
  exact ⟨fun h => Submodule.mem_map.mpr ⟨_,h,(Trip.product S.f w).linear.apply_symm_apply _⟩,
    fun h => by
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp h
      simpa using hy⟩

omit [FiniteDimensional ℝ E] in
theorem fixed_word (h : S.stable p V) (w : List A) : planes S.f w V = V := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change direction (S.f a) (planes S.f w V) = _
    rw [ih,h.2]

end Similarities

end CutOverlaps.History.Junction
end

/-! The compact parameter set of unit vectors in the carrier
quotient, and its relation to ambient line kernels. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report Views Module
open scoped RealInnerProductSpace

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

def axes (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) :=
  {v : E | v ∈ (S.carrier p).direction ∧ v ∈ Wᗮ ∧ ‖v‖ = 1}

variable {v : E}

theorem axes_compact (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) :
    IsCompact (S.axes p W) := by
  have e : S.axes p W = Metric.sphere (0:E) 1 ∩
      ((S.carrier p).direction ⊓ Wᗮ : Submodule ℝ E) := by
    ext x
    simp only [axes,mem_setOf_eq,mem_inter_iff,Metric.mem_sphere,dist_zero_right]
    exact ⟨fun z => ⟨z.2.2,z.1,z.2.1⟩,fun z => ⟨z.2.1,z.2.2,z.1⟩⟩
  rw [e]
  exact (isCompact_sphere _ _).inter_right
    (Submodule.closed_of_finiteDimensional _)

theorem another (l : W < V) (h : V ≤ (S.carrier p).direction) :
    ∃ v ∈ S.axes p W, v ∈ V := by
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (W : Set E) ⊂ V from l)
  have e : proj W x ≠ 0 := fun e => nx (projection_kill.mp e)
  have g : proj W x ∈ V := by
    rw [proj,Submodule.starProjection_orthogonal_val]
    exact V.sub_mem hx (l.le (W.starProjection_apply_mem _))
  let v := ‖proj W x‖⁻¹ • proj W x
  have hv : v ∈ V := V.smul_mem _ g
  refine ⟨v,⟨h hv,Wᗮ.smul_mem _ (across _ _),?_⟩,hv⟩
  change ‖‖proj W x‖⁻¹ • proj W x‖ = 1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]

theorem axis_not (hv : v ∈ S.axes p W) : v ∉ W := by
  intro e
  have q := identity_on hv.2.1
  rw [projection_kill.mpr e] at q
  have z := hv.2.2
  rw [←q,norm_zero] at z
  exact zero_ne_one z

theorem axis_line (w : S.stable p W) (hv : v ∈ S.axes p W) :
    plus W v ∈ S.Lines p W :=
  ⟨below,into w.1 hv.1,rank_step (axis_not hv)⟩

theorem is_axis (j : J ∈ S.Lines p W) : ∃ v ∈ S.axes p W, J = plus W v := by
  have a := j.2.2
  have l : W < J := j.1.lt_of_ne (by intro e; rw [e] at a; omega)
  obtain ⟨y,hy,ey⟩ := another l j.2.1
  exact ⟨y,hy,(Submodule.eq_of_le_of_finrank_le (into l.le ey)
    (by rw [a,rank_step (axis_not hy)])).symm⟩

theorem lines_nonempty (w : S.stable p W) (l : W < (S.carrier p).direction) :
    (S.Lines p W).Nonempty := by
  obtain ⟨v,hv,_⟩ := another (S := S) (p := p) l le_rfl
  exact ⟨_,axis_line w hv⟩

omit [FiniteDimensional ℝ E] in
theorem unturn_axis (h : S.stable p (S.carrier p).direction)
    (w : S.stable p W) (hv : v ∈ S.axes p W) (u : List A) :
    S.unturn u v ∈ S.axes p W := by
  refine ⟨(S.unturn_mem _ _ _).mpr (by rw [fixed_word h]; exact hv.1),?_,
    (S.unturn_norm _ _).trans hv.2.2⟩
  apply (W.mem_orthogonal' _).mpr
  intro y hy
  have sur : Function.Surjective (S.unturn u) := by
    intro x
    exact ⟨(Trip.product S.f u).linear ((Trip.factor S.ρ u)⁻¹ • x),by
      rw [unturn,(Trip.product S.f _).linear.symm_apply_apply,
        smul_inv_smul₀ (Trip.factor_pos S.pos _).ne']⟩
  obtain ⟨x,rfl⟩ := sur y
  rw [S.unturn_mem,fixed_word w] at hy
  exact ((S.inverseRotation u).inner_map_map _ _).trans ((W.mem_orthogonal' _).mp hv.2.1 x hy)

end Similarities

namespace IntegrableWords
open Similarities
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]

theorem carrier_stable (d : IntegrableWords p S) : S.stable p (S.carrier p).direction := by
  refine ⟨le_rfl,fun a => ?_⟩
  change planes S.f [a] _ = _
  rw [←directs]
  exact congrArg AffineSubspace.direction (d.preserves a)

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Exact transport of projected metrics through affine prefixes and
closure of line kernels under the inverse word rotation. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report Views Module
open scoped RealInnerProductSpace

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

variable {v : E}

theorem plane_axis (u : List A) (w : S.stable p W) (hv : v ∈ S.axes p W)
    (z : S.unturn u v ∈ S.axes p W) :
    planes S.f u (plus W (S.unturn u v)) = plus W v := by
  have l : plus W v ≤ planes S.f u (plus W (S.unturn u v)) := by
    apply into
    · exact (fixed_word w u).ge.trans ((ordered S.f u).mpr below)
    exact (S.unturn_mem _ _ _).mp added
  exact (Submodule.eq_of_le_of_finrank_le l (by rw [rank,rank_step (axis_not hv),
    rank_step (axis_not z)])).symm

theorem transported (u : List A) (J : Submodule ℝ E) (S : Similarities A E)
    (x y : E) :
    dist (proj (planes S.f u J) (points S.f u x)) (proj (planes S.f u J) (points S.f u y)) =
      Trip.factor S.ρ u * dist (proj J x) (proj J y) := by
  rw [←Trip.product_apply,←Trip.product_apply]
  exact changing_kernel (Trip.product_plane S.f u J) (Trip.factor_pos S.pos u)
    (fun x y => by rw [Trip.product_apply,Trip.product_apply,S.multiply]) x y

theorem line_allows (h : S.stable p (S.carrier p).direction) (w : S.stable p W)
    (pe : 0 ≤ ε) (j : J ∈ S.Lines p W) : S.Allows (S.Lines p W) J ε := by
  obtain ⟨v,hv,rfl⟩ := is_axis j
  intro u
  have y := unturn_axis h w hv u
  refine ⟨_,axis_line w y,fun x z => ?_⟩
  have e := S.transported u (plus W (S.unturn u v)) x z
  rw [plane_axis u w hv y] at e
  exact e.ge.trans (le_add_of_nonneg_right (mul_nonneg pe
    (mul_nonneg (Trip.factor_pos S.pos _).le dist_nonneg)))

end Similarities

end CutOverlaps.History.Junction
end

/-! Robust projection inequality for every partial orbit span.
The proof adjoins one independent vector at a time. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report Views Module
open scoped RealInnerProductSpace

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

variable [BorelSpace E] {v : E}

/-- The quantitative induction invariant for a partial span of the
backward orbit. The same finite list is used for every law. -/
structure Chart (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (v : E) (V : Submodule ℝ E) : Prop where
  start : W ≤ V
  inside : V ≤ (S.carrier p).direction
  generated : ∀ U : Submodule ℝ E, W ≤ U → (∀ w, S.unturn w v ∈ U) → V ≤ U
  budget : ∀ ε : ℝ, 0 < ε → ∃ (δ b : ℝ) (L : Finset (List A)), 0 < δ ∧
    ∀ f : List A → E, (∀ w ∈ L, ‖f w‖ ≤ 1 ∧ dist (S.unturn w v) (f w) ≤ δ) →
    ∃ U : Submodule ℝ E, W ≤ U ∧ ‖proj V - proj U‖ ≤ ε ∧
      ∀ (μ : Measure E), IsProbabilityMeasure μ → ∀ R, Bounded μ R →
      ∀ (t q : ℝ), (∀ w ∈ L, q ≤ Views.deficit μ W (plus W (f w)) t) →
      (dimension V - dimension W) * q ≤ Views.deficit μ W U t + b

namespace Chart

theorem base (w : S.stable p W) (v : E) : S.Chart p W v W := by
  refine ⟨le_rfl,w.1,fun _ h _ => h,fun ε pe => ⟨1,0,∅,one_pos,?_⟩⟩
  intro f _
  exact ⟨W,le_rfl,by simp [pe.le],fun _ _ _ _ _ _ _ => by simp [Views.deficit]⟩

theorem extend (h : S.Chart p W v V) (u : List A)
    (hu : S.unturn u v ∈ (S.carrier p).direction) (n : S.unturn u v ∉ V) :
    S.Chart p W v (plus V (S.unturn u v)) := by
  refine ⟨h.start.trans below,into h.inside hu,
    fun A l e => into (h.generated A l e) (e u),?_⟩
  intro ε pe
  let a := ‖proj V (S.unturn u v)‖/2
  have pa : 0 < a := half_pos (norm_pos_iff.mpr (fun e => n (projection_kill.mp e)))
  obtain ⟨r,pr,er⟩ := robust n pe
  obtain ⟨δ,b,L,pδ,ind⟩ := h.budget r pr
  refine ⟨min r δ,b + pairOverhead E a,insert u L,lt_min pr pδ,?_⟩
  intro f hf
  obtain ⟨puf,quf⟩ := hf u (Finset.mem_insert_self _ _)
  obtain ⟨U,wu,eu,bu⟩ := ind f (fun w hw =>
    let e := hf w (Finset.mem_insert_of_mem hw)
    ⟨e.1,e.2.trans (min_le_right _ _)⟩)
  obtain ⟨angle,near⟩ := er U eu (f u) (quf.trans (min_le_left _ _))
  refine ⟨_,wu.trans below,near,?_⟩
  intro μ _ R bd t q eq
  have x := bu μ inferInstance R bd t q fun w hw => eq w (Finset.mem_insert_of_mem hw)
  have y := eq u (Finset.mem_insert_self _ _)
  have z := Views.submodular bd wu puf pa angle t
  have s : dimension (plus V (S.unturn u v)) = dimension V + 1 := by
    rw [dimension,rank_step n,Nat.cast_add,Nat.cast_one]
    rfl
  rw [s]
  linarith only [x,y,z]
end Chart

end Similarities

end CutOverlaps.History.Junction
end

/-! A maximal partial span is invariant. Positive words suffice,
without a closure theorem for the rotation semigroup. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report Views Module
open scoped RealInnerProductSpace

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

variable [BorelSpace E] {v : E}

theorem determined (w : S.stable p W) (h : S.Chart p W v V)
    (total : ∀ u, S.unturn u v ∈ V) : S.stable p V := by
  refine ⟨h.inside,fun a => ?_⟩
  change planes S.f [a] V = V
  have e : V ≤ planes S.f [a] V := by
    apply h.generated
    · exact (fixed_word w [a]).ge.trans ((ordered S.f [a]).mpr h.start)
    intro u
    apply (S.unturn_mem [a] _ _).mp
    rw [←S.unturn_more]
    exact total _
  exact (Submodule.eq_of_le_of_finrank_le e (rank S.f [a] V).le).symm

theorem orbit_chart (h : S.stable p (S.carrier p).direction) (w : S.stable p W)
    (hv : v ∈ S.axes p W) :
    ∃ V, S.stable p V ∧ W < V ∧ S.Chart p W v V := by
  let q := fun n => ∃ V, S.Chart p W v V ∧ finrank ℝ V = n
  let n := Nat.findGreatest q (finrank ℝ E)
  have l : q (finrank ℝ W) := ⟨W,Chart.base w v,rfl⟩
  have a : q n := Nat.findGreatest_spec (Submodule.finrank_le W) l
  obtain ⟨V,b,e⟩ := a
  have f : ∀ u, S.unturn u v ∈ V := by
    intro u
    by_contra z
    let J := plus V (S.unturn u v)
    have j : q (finrank ℝ J) := ⟨_,b.extend _ (unturn_axis h w hv u).1 z,rfl⟩
    have c : finrank ℝ J ≤ n := Nat.le_findGreatest (Submodule.finrank_le J) j
    change finrank ℝ (plus _ _) ≤ n at c
    rw [rank_step z,e] at c
    omega
  refine ⟨V,determined w b f,b.start.lt_of_ne ?_,b⟩
  intro eq
  have x := f []
  rw [S.unturn_nil,←eq] at x
  exact axis_not hv x

end Similarities

end CutOverlaps.History.Junction
end

/-! Uniform control of the invariant projected dimension under any
fixed density bound. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

variable {C : ℝ} {ν : Measure E}

omit [Nonempty A] [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] in
theorem domination (le : ν ≤ ENNReal.ofReal C • S.measure p) :
    ∃ R, Mesh.Bounded ν R := by
  have ac : ν ≪ S.measure p := (Measure.absolutelyContinuous_of_le le).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  obtain ⟨R,r,h⟩ := d.bounded
  refine ⟨R,r.le,ac.ae_le ?_⟩
  exact (ae_map_iff S.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)

theorem projected_uniform (w : S.stable p W) (_pc : 0 ≤ C) {η : ℝ} (pe : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ ν : Measure E, IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal C • S.measure p →
      |Views.rate ν W t / t - S.D p W| < η := by
  obtain ⟨R,b⟩ := d.mesh_support W
  have m := (proj W).continuous.measurable
  haveI : IsProbabilityMeasure ((S.measure p).map (proj W)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  filter_upwards [Mesh.uniform_rate b (d.projected w).pointwise
    (le_max_left (1:ℝ) C) pe] with t ht
  intro ν _ h
  haveI : IsProbabilityMeasure (ν.map (proj W)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  have e := Measure.map_mono h m
  rw [Measure.map_smul] at e
  apply ht _ inferInstance (e.trans ?_)
  intro U
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

theorem projected_ceil (w : S.stable p W) (pc : 0 ≤ C) {η : ℝ} (pe : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ ν : Measure E, IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal C • S.measure p →
      Views.rate ν W t ≤ (S.D p W + η) * t := by
  filter_upwards [d.projected_uniform w pc pe,eventually_gt_atTop (0:ℝ)] with t ht pt
  intro ν h e
  exact (div_le_iff₀ pt).mp ((sub_lt_iff_lt_add'.mp (abs_lt.mp (ht ν h e)).2).le)

end IntegrableWords

end CutOverlaps.History.Junction
end
