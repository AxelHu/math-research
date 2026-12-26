import CutOverlaps.JunctionBackward
import CutOverlaps.JunctionCodings

/-! Data at a stationary endpoint. The contraction ratios are independent of any choice of spelling. No condition on common information at the cut is imposed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

structure Data (p : Law A) (S : Similarities A E) : Prop where
  clock : Integrable S.loss p.μ
  loss_floor : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ -Real.log (S.ρ i)
  radius : ∃ R : ℝ, 1 ≤ R ∧ (∀ x, ‖S.Y x‖ ≤ R) ∧
    ∀ a y, ‖y‖ ≤ R → ‖S.f a y‖ ≤ R
  span : ∀ᵐ z ∂p.pasts, affineSpan ℝ (S.pointLaw p z).support = ⊤

namespace Data
variable (d : Data p S)
include d

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded : S.bounded := by
  obtain ⟨R,h,b,_⟩ := d.radius
  exact ⟨R,zero_lt_one.trans_le h,b⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem trap : ∃ R : ℝ, Trap S (0:E) R := by
  obtain ⟨R,h,b,g⟩ := d.radius
  refine ⟨R,h,fun x => by simpa using b x,fun w => ?_⟩
  rw [dist_zero_right]
  induction w with
  | nil => exact (norm_zero (E:=E)).trans_le (zero_le_one.trans h)
  | cons a w ih => exact g _ _ ih

theorem carrier : S.carrier p = ⊤ := by
  obtain ⟨z,h,k⟩ := (d.span.and (S.pointLaw_ac p)).exists
  apply top_unique
  rw [←h]
  exact affineSpan_mono ℝ k.support_mono

theorem full_span : ∀ᵐ z ∂p.pasts, affineSpan ℝ (S.pointLaw p z).support = S.carrier p := by
  rw [d.carrier]
  exact d.span

theorem direction_top : (S.carrier p).direction = ⊤ := by
  rw [d.carrier,AffineSubspace.direction_top]

theorem stable : S.stable p (S.carrier p).direction := by
  rw [d.direction_top]
  exact ⟨by rw [d.direction_top],fun a => (Submodule.orderIsoMapComap (S.f a).linear).map_top⟩

end Data

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bottom (p : Law A) (S : Similarities A E) : S.stable p ⊥ :=
  ⟨bot_le,fun a => (Submodule.orderIsoMapComap (S.f a).linear).map_bot⟩
end Exchange
end CutOverlaps.History.Junction
end

/-! Passing an exponent to an arbitrary dominated law and
comparing two readings of the same positive event. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Density

variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSpace Ω]
    [BorelSpace E] {ν μ : Measure E} {ξ : Measure Ω}
    {D D' a : ℝ} {F G : Ω → E}

theorem sub_exact [SecondCountableTopology E] [HasBesicovitchCovering E]
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (ac : ν ≪ μ) (e : Ball.Exact μ D) :
    Ball.Exact ν D := by
  filter_upwards [ac.ae_le e,Measure.support_mem_ae,
    ac.ae_le (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae),
    Besicovitch.ae_tendsto_rnDeriv μ ν,Measure.rnDeriv_pos' ac,μ.rnDeriv_lt_top ν]
    with x hx sv sm lim pos fin
  have l := (ENNReal.continuousAt_toReal fin.ne).tendsto.comp lim
  simp only [Function.comp_def,ENNReal.toReal_div] at l
  have p := ENNReal.toReal_pos pos.ne' fin.ne
  have j := l.inv₀ p.ne'
  simp only [inv_div] at j
  apply (closed_iff sv).mp
  exact multiply ((closed_iff sm).mpr hx) (support_closed sm)
    (support_closed sv) j (inv_pos.mpr p)

theorem scaled_eq [NeZero ξ] (mf : Measurable F) (mg : Measurable G)
    (f : Ball.Exact (ξ.map F) D) (g : Ball.Exact (ξ.map G) D') (pa : 0 < a)
    (e : ∀ᵐ x ∂ξ, ∀ᵐ y ∂ξ, dist (F y) (F x) = a * dist (G y) (G x)) : D = D' := by
  obtain ⟨x,hx,i,j⟩ := (e.and ((ae_of_ae_map mf.aemeasurable f).and
    (ae_of_ae_map mg.aemeasurable g))).exists
  have h (r : ℝ) : (ξ.map F).real (ball (F x) (a*r)) =
      (ξ.map G).real (ball (G x) r) := by
    rw [Measure.real_def,Measure.map_apply mf measurableSet_ball,Measure.real_def,
      Measure.map_apply mg measurableSet_ball]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hx] with y hy
    exact propext (show dist (F y) (F x) < a*r ↔ dist (G y) (G x) < r by
      rw [hy,mul_lt_mul_iff_right₀ pa])
  have l := change_scale i pa
  simp only [Exponent,h] at l
  exact tendsto_nhds_unique l j

end Density

end CutOverlaps.History.Junction
end

/-! Crossing thresholds and translated observations with arbitrary integrable losses. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem crossings (d : Data p S) :
    ∃ a, Outbound p S a ∧ Inbound p S a := by
  obtain ⟨a,pa,base⟩ := d.loss_floor
  obtain ⟨f,r⟩ := ladders pa base
  have pm : MeasurePreserving (shift (-1)) p.μ p.μ := by simpa using p.moves_back 1
  refine ⟨a,⟨f,r,p.moves,?_,?_,fun _ => (S.loss_pos _).le,
    S.loss_m.comp (measurable_shift _),pm.integrable_comp_of_integrable d.clock⟩,
    ⟨r,f,p.moves_back,fun _ _ => rfl,?_,fun _ => (S.loss_pos _).le,S.loss_m,d.clock⟩⟩
  · intro i x
    simp only [rear,back]
  · intro i x
    rw [front_add,front_one,add_at,Nat.cast_add,Nat.cast_one,add_neg_cancel_right]
  intro i x
  rw [rear_add,rear_one,add_at,Nat.cast_add,Nat.cast_one,neg_add_rev,add_comm (-1)]

namespace Data
variable (d : Data p S)
include d

theorem mesh_support (V : Submodule ℝ E) :
    ∃ R, Mesh.Bounded ((S.measure p).map (proj V)) R := by
  obtain ⟨R,r,h⟩ := d.bounded
  refine ⟨R,r.le,?_⟩
  rw [Similarities.measure,Measure.map_map (proj V).continuous.measurable S.measurable]
  refine (ae_map_iff (S.project_m V).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr ?_
  exact ae_of_all _ fun x => (projection_bound V _).trans (h x)

theorem grid_finite (V : Submodule ℝ E) (t : ℝ) :
    FiniteCost p.μ (Mesh.read (S.project_m V) t) := by
  have e : MeasurePreserving (S.project V) p.μ ((S.measure p).map (proj V)) :=
    ⟨S.project_m _,(Measure.map_map (proj V).continuous.measurable S.measurable).symm⟩
  obtain ⟨R,h⟩ := d.mesh_support V
  haveI : IsProbabilityMeasure ((S.measure p).map (proj V)) :=
    Measure.isProbabilityMeasure_map (proj V).continuous.measurable.aemeasurable
  exact Report.cost_pull e (grid_bound h.1 h.2 t).1

end Data

theorem translates (d : Data p S) (W : Submodule ℝ E) (v : E) (t : ℝ) :
    FiniteCost p.μ (watch S W v t) ∧
    |Forecast.price p.μ (watch S W v t) - Views.rate (S.measure p) W t| ≤ Mesh.adjust E 0 := by
  rw [Views.rate,←IntegrableWords.path_grid]
  have e := Mesh.change_grid (S.project_m W) ((S.project_m W).add_const v) t t
    (d.grid_finite W t) (ae_of_all _ fun _ => mem_univ _) one_pos
    (fun x _ y _ => by simp)
  simpa only [watch,Forecast.price,sub_self,Real.log_one,add_zero,abs_zero] using e

theorem conditional_grid (d : Data p S) (W : Submodule ℝ E) (z : Stream A) (b : ℝ) :
    FiniteCost (p.fresh z) (Mesh.read (S.project_m W) b) ∧
      Forecast.price (p.fresh z) (Mesh.read (S.project_m W) b) =
        Views.rate (S.pointLaw p z) W b := by
  obtain ⟨R,r,h⟩ := d.bounded
  have m : MeasurePreserving (S.project W) (p.fresh z) ((S.pointLaw p z).map (proj W)) :=
    ⟨S.project_m _,(Measure.map_map (proj W).continuous.measurable S.measurable).symm⟩
  haveI : IsProbabilityMeasure ((S.pointLaw p z).map (proj W)) :=
    Measure.isProbabilityMeasure_map (proj W).continuous.measurable.aemeasurable
  have y : Mesh.Bounded (S.pointLaw p z) R := ⟨r.le,(ae_map_iff S.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)⟩
  exact ⟨cost_pull m (grid_bound r.le (Views.bounded_map y W).2 b).1,
    congrArg (fun u => u * Real.log 2) (h_pull m (Mesh.cell E b))⟩

theorem actual_m (d : Data p S) (W : Submodule ℝ E) (b : ℝ) :
    Measurable (fun z => Views.rate (S.pointLaw p z) W b) := by
  rw [←funext (fun z => (conditional_grid d W z b).2)]
  exact (entropy_measurable p.fresh _).mul_const _
end Exchange
end CutOverlaps.History.Junction
end

/-! Transfer a difference of the two normalized affine maps to the inverse branches. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

theorem Data.maps_carrier (d : Data p S) (v : List A) {x : E} (_ : x ∈ S.carrier p) :
    points S.f v x ∈ S.carrier p := by rw [d.carrier]; trivial

theorem all_carrier (d : Data p S) (_ : o ∈ S.carrier p) (x : Path A) :
    S.Y x ∈ S.carrier p := by rw [d.carrier]; trivial

theorem carrier_preimage (d : Data p S) (v : List A) {x : E}
    (_ : x ∈ S.carrier p) : ∃ y ∈ S.carrier p, points S.f v y = x := by
  rw [d.carrier]
  refine ⟨(Trip.product S.f v).symm x,by trivial,?_⟩
  simpa only [Trip.product_apply] using (Trip.product S.f v).apply_symm_apply x

theorem probe_hit (d : Data p S) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (small : R * Trip.factor S.ρ (chunk k x) ≤ c)
    (hit : 2*c*distance S p W o v₁ v₂ ≤ ‖diff S W v₁ v₂ (S.Y x)‖) :
    ‖diff S W v₁ v₂ (points S.f (chunk k x) o)‖ ∈
      Icc (c * distance S p W o v₁ v₂) ((1+R) * distance S p W o v₁ v₂) := by
  let y := points S.f (chunk k x) o
  let D := distance S p W o v₁ v₂
  have hy : y ∈ S.carrier p := d.maps_carrier _ po
  have pD : 0 ≤ D := distance_nn ..
  have a : dist (S.Y x) y ≤ c := by
    unfold y
    rw [S.code.iterate x k,S.multiply,mul_comm]
    exact (mul_le_mul_of_nonneg_right (tr.bound _) (Trip.factor_pos S.pos _).le).trans small
  constructor
  · have h := (slope_dist (all_carrier d po x) hy W o v₁ v₂).trans
      (mul_le_mul_of_nonneg_left a pD)
    rw [dist_eq_norm] at h
    linarith only [hit,h,norm_sub_norm_le (diff S W v₁ v₂ (S.Y x)) (diff S W v₁ v₂ y)]
  have h := (slope_dist hy po W o v₁ v₂).trans
    (mul_le_mul_of_nonneg_left (tr.base (chunk k x)) pD)
  rw [dist_eq_norm] at h
  have z : ‖diff S W v₁ v₂ o‖ ≤ D := le_max_left _ _
  linarith only [h,z,norm_sub_norm_le (diff S W v₁ v₂ y) (diff S W v₁ v₂ o)]

theorem swap_error (d : Data p S) (po : o ∈ S.carrier p)
    (tr : Trap S o R) {y : E} (e : points S.f (v₁++r) y = points S.f (v₂++r) o)
    (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂)
    (low : distance S p W o v₁ v₂ * R ≤ α * Real.exp (-t)) (x : Path A) :
    dist (proj W (points S.f (v₁++r) (S.Y x+(y-o))))
      (proj W (points S.f (v₂++r) (S.Y x))) ≤
      Trip.factor S.ρ (v₁++r) * (α * Real.exp (-t)) := by
  rw [dist_eq_norm,pull_error e eq,norm_smul,Real.norm_of_nonneg (Trip.factor_pos S.pos _).le,
    ←dist_eq_norm,S.factor_append,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Trip.factor_pos S.pos _).le
  refine (slope_dist (d.maps_carrier r (all_carrier d po x)) (d.maps_carrier r po)
    W o v₁ v₂).trans ?_
  rw [S.multiply,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Trip.factor_pos S.pos _).le
  exact (mul_le_mul_of_nonneg_left (tr.bound _) (distance_nn ..)).trans low

theorem moved_words (d : Data p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (far : T ≤ a-t) (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂)
    (sz : distance S p W o v₁ v₂ ∈ Icc (c₁ * Real.exp (-a)) (C₁ * Real.exp (-a)))
    (eligible : front S k x ∈ Icc (a-t) (a-t+b))
    (hit : 2*c*distance S p W o v₁ v₂ ≤ ‖diff S W v₁ v₂ (S.Y x)‖)
    (len : spanCost S (s ++ (v₁ ++ chunk k x)) ∈ Icc u (u+B)) :
    ∃ z, Moved S p W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α
      (s ++ (v₁ ++ chunk k x)) (s ++ (v₂ ++ chunk k x)) z := by
  let r := chunk k x
  obtain ⟨y,hy,e⟩ := carrier_preimage d (v₁++r) (d.maps_carrier (v₂++r) po)
  obtain ⟨small,ang⟩ := scale_loss (S := S) (r := r) tr.pos p2 sz.2 eligible.1 low rot far
  have p := probe_hit d po tr (k := k) (x := x) small hit
  rw [pull_size w e eq] at p
  have bounds := scale_range pc tr.pos p1 p2 sz eligible p
  have nz := (mul_pos (mul_pos pc p1) (Real.exp_pos _)).trans_le bounds.1
  exact ⟨_,len,pull_axis w po hy nz,bounds,pair_error w (swap_error d po tr e eq ang) s⟩

theorem bad_partner (d : Data p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (r : Ladder (rear S) a)
    (no : NoSwap p S W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α L G)
    (far : T ≤ level j-t)
    (early : spanCost S (List.ofFn w₁) + (level j-t+b) ≤ u)
    (pair : band S p W o c₁ C₁ j w₁ w₂)
    (el : front S k x ∈ Icc (level j-t) (level j-t+b))
    (probe : 2*c*distance S p W o (List.ofFn w₁) (List.ofFn w₂) ≤
      ‖diff S W (List.ofFn w₁) (List.ofFn w₂) (S.Y x)‖) :
    endpoint k w₁ x ∈ penalty S L T u B G ∨ endpoint k w₂ x ∈ penalty S L T u B G := by
  by_cases g : endpoint k w₁ x ∈ penalty S L T u B G
  · exact Or.inl g
  obtain ⟨m,hm⟩ := earlier r el early g
  have hy := hm
  rw [same_cost pair.1] at hy
  rw [past_cost,long_past] at hm
  obtain ⟨z,e⟩ := moved_words d w po tr pc p1 p2 low rot far pair.1 pair.2 el probe hm
  have eq := equal_near w₁ w₂ x (length_after r el far g)
  have h := no _ _ eq _ hy z (by rw [long_past,long_past]; exact e)
  exact h.imp (fun a => Or.inl (Or.inl a)) (fun a => Or.inl (Or.inl a))
end Exchange
end CutOverlaps.History.Junction
end

/-! The conditional support assumption gives a uniform family of displacement probes. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

open Detect
variable {o : E}

theorem enough_pasts (d : Data p S) (o : E) {ζ : ℝ} (pz : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ p.pasts.real (ready S p o δ)ᶜ ≤ ζ := by
  let a := fun n : ℕ => 1/((n:ℝ)+1)
  let B := fun n => (ready S p o (a n))ᶜ
  have m (n) : MeasurableSet (B n) := (ready_m _ _ _ _).compl
  have h : Tendsto (fun n => ∫ z, Bridge.bit (B n) z ∂p.pasts) atTop (𝓝 0) := by
    rw [←integral_zero (μ := p.pasts) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (Bridge.bit_m (m n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs];exact Bridge.bit_abs _ _
    filter_upwards [d.full_span] with z hz
    obtain ⟨δ,pos,fit⟩ := mean_floor (S.pointLaw p z) o
    rw [hz] at fit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds pos)] with n le
    have no : z ∉ B n := not_not.mpr fun u hu => le.le.trans (fit u hu)
    simp [Bridge.bit,no]
  obtain ⟨n,low⟩ := (h.eventually (gt_mem_nhds pz)).exists
  exact ⟨a n,by unfold a;positivity,by simpa [Bridge.bit,integral_indicator (m n),B] using low.le⟩

theorem Data.probes (d : Data p S) (_po : o ∈ S.carrier p)
    {ζ : ℝ} (pz : 0 < ζ) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ n, ∃ B : Set (Word A n),
      p.μ.real {x | block 0 n x ∉ B} ≤ ζ ∧
      ∀ v ∈ B, ∀ (b : E) (L : E →L[ℝ] E),
        (∀ x ∈ (S.carrier p).directionᗮ, L x = 0) →
          a ≤ Bridge.outside p v {x | 2*c*max ‖b‖ ‖L‖ ≤ ‖b + L (S.Y x-o)‖} := by
  obtain ⟨δ,pd,small⟩ := enough_pasts d o (half_pos pz)
  let a := min (δ/2) 1
  have pa : 0 < a := lt_min (half_pos pd) zero_lt_one
  refine ⟨δ/4,a/2,by positivity,half_pos pa,fun n => ?_⟩
  have m := ready_m S p o δ
  obtain ⟨B,bad,good⟩ := retain (μ := p.pasts) (last_m n) m
  refine ⟨B,?_,fun v hv b L kill => ?_⟩
  · have h := transfer p n Bᶜ (Set.to_countable _).measurableSet
    exact h.le.trans (bad.trans (by linarith only [small]))
  let u : Form E := (b,L)
  have e : Bridge.mass p v = p.pasts.real {z | last n z = v} :=
    transfer p n {v} (measurableSet_singleton v)
  have mt : MeasurableSet {z | last n z = v} := last_m n (measurableSet_singleton v)
  have h := through p mt m (hit_m S o u (δ/2)) (fun _ hz => chance pd hz u kill)
  obtain ⟨pos,t⟩ := good v hv
  rw [show 2*(δ/4) = δ/2 by ring]
  change a/2 ≤ Bridge.outside p v (hit S o u (δ/2))
  apply le_of_mul_le_mul_left _ (show 0 < Bridge.mass p v by rwa [e])
  rw [Detect.across,e,show p.pasts.real {z | last n z = v} * (a/2) =
    p.pasts.real {z | last n z = v} / 2 * a by ring]
  exact (mul_le_mul_of_nonneg_right t pa.le).trans h
end Exchange
end CutOverlaps.History.Junction
end

/-! A restriction by grid information controls every ball at that scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {μ : Measure E} [IsProbabilityMeasure μ]

def lightCells (μ : Measure E) (θ b : ℝ) := {x | θ*b ≤ Mesh.cost μ b x}

omit [IsProbabilityMeasure μ] in
theorem light_m (μ : Measure E) (θ b : ℝ) : MeasurableSet (lightCells μ θ b) :=
  measurableSet_le measurable_const (Mesh.cost_m μ b)

theorem one_cell (i : Index E) :
    μ.real (lightCells μ θ b ∩ (cell E b).fibre i) ≤ Real.exp (-(θ*b)) := by
  rcases (lightCells μ θ b ∩ (cell E b).fibre i).eq_empty_or_nonempty with h|⟨x,h,k⟩
  · rw [h,measureReal_empty]
    exact (Real.exp_pos _).le
  refine (measureReal_mono inter_subset_right).trans ?_
  change mass μ (cell E b) i ≤ _
  rw [←show cell E b x = i from k]
  rcases (nn μ (cell E b) (cell E b x)).eq_or_lt with e|e
  · rw [←e]
    exact (Real.exp_pos _).le
  have eq : Mesh.cost μ b x = -Real.log (mass μ (cell E b) (cell E b x)) :=
    div_mul_cancel₀ _ log_two_pos.ne'
  change θ*b ≤ Mesh.cost μ b x at h
  rw [eq] at h
  exact (Real.log_le_iff_le_exp e).mp (by linarith only [h])

theorem local_mass (pc : 0 ≤ C) (high : overhead E C ≤ (θ-κ)*b) (y : E) :
    μ.real (lightCells μ θ b ∩ {v | dist v y ≤ C * Real.exp (-b)}) ≤ Real.exp (-(κ*b)) := by
  let s := box (key b y) (side E C 0)
  have j : lightCells μ θ b ∩ {v | dist v y ≤ C * Real.exp (-b)} ⊆
      ⋃ i ∈ s, lightCells μ θ b ∩ (cell E b).fibre i := by
    rintro x ⟨h,k⟩
    refine mem_iUnion₂.mpr ⟨key b x,?_,h,rfl⟩
    apply Mesh.reaches
    rwa [Real.exp_zero,mul_one]
  refine (measureReal_mono j (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => one_cell i)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  have pos : (0:ℝ) < s.card := by exact_mod_cast (box_live _ _).card_pos
  have cost : Real.log s.card ≤ overhead E C := by
    simpa [s] using (box_price (key b y) (R:=C) (g:=0) pc le_rfl)
  rw [←Real.exp_log pos,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [cost,high]
end Exchange
end CutOverlaps.History.Junction
end

/-! Uniformity in the input threshold for any fixed fraction retained in the crossing rows. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {K : Set (Submodule ℝ E)} {η : ℝ}

def Spreads (p : Law A) (S : Similarities A E) (K : Set (Submodule ℝ E)) (κ ε : ℝ) :=
  (∀ J ∈ K, S.Allows K J 0) ∧ ∀ C, 0 ≤ C → ∀ δ, 0 < δ →
    ∀ᶠ b : ℝ in atTop, ∃ F : Set (Stream A), MeasurableSet F ∧ p.pasts.real F ≤ δ ∧
      ∀ᵐ z ∂p.pasts, z ∉ F → Clean S (p.fresh z) K b C b κ ε

theorem clean_pass (r : Outbound p S a) (h : Spreads p S K κ ε)
    (pc : 0 ≤ C) (pd : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∃ F : Set (Path A), MeasurableSet F ∧
      p.μ.real F ≤ δ ∧ ∀ᵐ x ∂p.μ, x ∉ F →
        Clean S ((pass r.here u 0).rows p x) K (u+b) C b κ ε := by
  obtain ⟨B,hb⟩ := (pass_tight r 0 (half_pos pd)).exists
  obtain ⟨η,pη,g⟩ := pass_past r (half_pos pd)
  have dd := h.2 (C * Real.exp B) (mul_nonneg pc (Real.exp_pos _).le)
  filter_upwards [dd _ pη] with b hh u pu
  obtain ⟨U,mU,cU,all⟩ := hh
  let T := pass r.here u 0
  let F := {x | u+B < front S (T.N x) x}
  have m : MeasurableSet F := measurableSet_lt measurable_const
    (select_m (f := front S) T.meas (front_m S))
  refine ⟨F ∪ T.last ⁻¹' U,m.union (T.last_m mU),?_,?_⟩
  · exact (measureReal_union_le _ _).trans
      ((add_le_add (hb u pu) (g U mU cU u pu _)).trans_eq (add_halves _))
  filter_upwards [recentered (p := p) T h.1 pc b u B κ ε,T.outer _ all] with x ax bx ex
  exact ax (not_lt.mp (not_or.mp ex).1) (bx (not_or.mp ex).2)

theorem prepare (r : Outbound p S a) (h : Spreads p S K κ ε)
    (bd : ∀ x, ‖S.Y x‖ ≤ R) (W : Submodule ℝ E) (pd : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∃ F : Set (Path A), MeasurableSet F ∧
      p.μ.real F ≤ δ ∧ ∀ᵐ x ∂p.μ, x ∉ F →
        ReadyRow p S K W u b κ ε R (pass r.here u 0) x := by
  filter_upwards [clean_pass r h (add_nonneg zero_le_one (width_pos E).le) pd]
    with b hb u pu
  obtain ⟨F,mf,c,f⟩ := hb u pu
  let T := pass r.here u 0
  refine ⟨F,mf,c,?_⟩
  filter_upwards [f,T.reads p] with x hx ex nf
  refine ⟨hx nf,pivot S W (chunk (T.N x) x),?_⟩
  filter_upwards [ex] with y hy
  rw [←hy]
  apply around_pivot bd
  unfold front
  rw [hy]
  exact pass_lower r.here u 0 x
end Exchange
end CutOverlaps.History.Junction
end

/-! The two marginal entropy assumptions and the conditional entropy rate. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

structure Profile (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (D : ℝ) : Prop where
  stable : S.stable p W
  pointwise : Ball.Exact ((S.measure p).map (proj W)) D
  window : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
    Views.rate (S.measure p) W (u+b) - Views.rate (S.measure p) W u ≤ (D+ε)*b

theorem past_rate (d : Data p S) (h : Profile p S W D) :
    ∀ᵐ z ∂p.pasts, Tendsto (fun b : ℝ => Views.rate (S.pointLaw p z) W b / b) atTop (𝓝 D) := by
  obtain ⟨R,r,b⟩ := d.bounded
  let m := (proj W).continuous.measurable
  haveI : IsProbabilityMeasure ((S.measure p).map (proj W)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  filter_upwards [S.pointLaw_ac p] with z ac
  haveI : IsProbabilityMeasure ((S.pointLaw p z).map (proj W)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  have k : Mesh.Bounded (S.pointLaw p z) R :=
    ⟨r.le,(ae_map_iff S.measurable.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ b)⟩
  exact Mesh.entropy_rate (Views.bounded_map k W) (Density.sub_exact (ac.map m) h.pointwise)

theorem rate_good (d : Data p S) (h : Profile p S W D) (l : κ < D) :
    Tendsto (fun b : ℝ => p.pasts.real
      {z | Views.rate (S.pointLaw p z) W b < κ * b}) atTop (𝓝 0) := by
  have m := actual_m d W
  have l₀ := past_rate d h
  let G := fun b => {x : Path A | κ*b ≤ Views.rate (S.pointLaw p (past x)) W b}
  have a : ∀ᵐ x ∂p.μ, ∀ᶠ b in atTop, x ∈ G b := by
    filter_upwards [ae_of_ae_map past_m.aemeasurable l₀] with x hx
    filter_upwards [hx.eventually_const_lt l,eventually_gt_atTop (0:ℝ)] with b hb pb
    exact ((lt_div_iff₀ pb).mp hb).le
  refine (Clock.eventually_full (G := G) (μ := p.μ) (fun b => measurableSet_le measurable_const
    ((m b).comp past_m)) a).congr (fun b => ?_)
  have f : MeasurePreserving past p.μ p.pasts := ⟨past_m,rfl⟩
  rw [←f.measureReal_preimage (measurableSet_lt (m b) measurable_const).nullMeasurableSet]
  apply congrArg (fun A => p.μ.real A)
  ext x
  simp only [G,mem_preimage,mem_compl_iff,mem_setOf_eq,not_le]
end Exchange
end CutOverlaps.History.Junction
end

/-! Coding only bounds the entropy bill. An injective spelling need not encode the contraction ratios. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {N : ℕ}

structure Spelling (p : Law A) (N : ℕ) where
  word : A → List (Fin N)
  injective : Function.Injective word
  long : ∀ a, 0 < (word a).length
  moment : Integrable (fun x => ((word (x 0)).length : ℝ)) p.μ

namespace Spelling
variable (c : Spelling p N)

def serial (w : List A) := w.flatMap c.word

def cost (x : Path A) := ((c.word (x 0)).length : ℝ)

def mean := ∫ x, c.cost x ∂p.μ

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem mean_nn : 0 ≤ c.mean := integral_nonneg fun _ => Nat.cast_nonneg _

def size (n : ℕ) := (reading A n).post (fun w => (c.serial w).length)

section
omit [Nonempty A]

theorem cost_m : Measurable c.cost := (letter A).measurable (fun a => ((c.word a).length:ℝ))

theorem length_sum (n : ℕ) (x : Path A) :
    (c.size n x : ℝ) = Drift.total (shift 1) c.cost n x := by
  change ((c.serial (chunk n x)).length : ℝ) = _
  induction n with
  | zero => simp [chunk,serial,Drift.total]
  | succ n ih =>
    rw [WordInfo.last,serial,List.flatMap_append,List.length_append,Nat.cast_add,
      show ((List.flatMap c.word (chunk n x)).length:ℝ) = _ from ih,Drift.total,Drift.total,
      Finset.sum_range_succ]
    simp [cost]

theorem length_integrable (n : ℕ) : Integrable (fun x => (c.size n x:ℝ)) p.μ := by
  simp only [length_sum]
  exact Drift.total_integrable p.erg.toMeasurePreserving c.moment n

theorem length_mean (n : ℕ) : (∫ x, (c.size n x:ℝ) ∂p.μ) = n * c.mean := by
  simp only [length_sum]
  by_cases h : n = 0
  · simp [h,Drift.total]
  have e := Average.average_integral p.erg.toMeasurePreserving c.cost_m
    c.moment n (Nat.pos_of_ne_zero h)
  unfold Average.avg at e
  rw [integral_div,div_eq_iff (Nat.cast_ne_zero.mpr h),mul_comm] at e
  exact e

end

include c in
theorem paid : Report.FiniteCost p.μ (letter A) := by
  haveI : Nonempty (Fin N) := ⟨(c.word (Classical.arbitrary A)).get ⟨0,c.long _⟩⟩
  have t := (Report.word_price ((letter A).post c.word) c.moment).1
  exact (Report.finer (Y := letter A) t (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ h => c.injective h)).1

end Spelling

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Data.positive_chi (d : Data p S) : 0 < Trip.chi p S.ρ := by
  have h (x : Path A) : 0 < -Real.log (S.ρ (x 0)) :=
    neg_pos.mpr (Real.log_neg (S.pos _) (S.small _))
  apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) d.clock).mpr
  have e : Function.support (fun x : Path A => -Real.log (S.ρ (x 0))) = univ :=
    Set.eq_univ_of_forall fun x => (h x).ne'
  rw [e,measure_univ]
  exact one_pos
end Exchange
end CutOverlaps.History.Junction
end

/-! A lower entropy bound leaves a fixed positive fraction with high information, uniformly over the measures in a bounded region. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {μ : Measure E} [IsProbabilityMeasure μ]

theorem entropy_cap (bd : Mesh.Bounded μ R) (pb : 0 < b) (pt : 0 ≤ θ) :
    Mesh.H μ b ≤ θ*b + μ.real (lightCells μ θ b) * (overhead E R + Module.finrank ℝ E * b) + 1 := by
  let U := lightCells μ θ b
  have m := light_m μ θ b
  have a := Mesh.selected bd m pb
  have i := bd.finite b
  have l : (∫ x in Uᶜ, Mesh.cost μ b x ∂μ) ≤ θ*b := by
    have q : (∫ x in Uᶜ, Mesh.cost μ b x ∂μ) ≤ ∫ _ in Uᶜ, θ*b ∂μ := by
      apply integral_mono_ae i.restrict (integrable_const _)
      filter_upwards [ae_restrict_mem m.compl] with x hx
      change ¬ θ*b ≤ Mesh.cost μ b x at hx
      exact (not_le.mp hx).le
    rw [setIntegral_const,smul_eq_mul] at q
    exact q.trans (mul_le_of_le_one_left (mul_nonneg pt pb.le) measureReal_le_one)
  rw [←Mesh.mean_cost,←integral_add_compl m i]
  unfold U at l
  linarith only [a,l]

theorem share (R : ℝ) (pt : 0 ≤ θ) (lt : θ < κ) :
    ∃ δ : ℝ, δ ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ b : ℝ in atTop,
      ∀ ν : Measure E, IsProbabilityMeasure ν → Mesh.Bounded ν R →
      κ*b ≤ Mesh.H ν b → ν.real (lightCells ν θ b)ᶜ ≤ 1-δ := by
  let L := |overhead E R| + Module.finrank ℝ E + 1
  have pl : 0 < L := by unfold L; positivity
  obtain ⟨δ,d,f⟩ := exists_between (lt_min one_pos (div_pos (sub_pos.mpr lt) pl))
  obtain ⟨d1,small⟩ := lt_min_iff.mp f
  have e := (lt_div_iff₀ pl).mp small
  refine ⟨δ,⟨d,d1⟩,?_⟩
  filter_upwards [eventually_gt_atTop (1 / (κ - θ - δ*L)),eventually_ge_atTop (1:ℝ)]
    with b hb h ν prob bd low
  have pb : 0 < b := zero_lt_one.trans_le h
  have k := (div_lt_iff₀ (sub_pos.mpr e)).mp hb
  have a : overhead E R + Module.finrank ℝ E * b ≤ L*b := by
    unfold L
    linarith only [le_abs_self (overhead E R),le_mul_of_one_le_right (abs_nonneg (overhead E R)) h,h]
  rw [measureReal_compl (light_m _ _ _),probReal_univ]
  apply sub_le_sub_left
  by_contra! bad
  have u := (mul_le_mul_of_nonneg_left a (show 0 ≤ ν.real (lightCells ν θ b) from
    measureReal_nonneg)).trans (mul_le_mul_of_nonneg_right bad.le (mul_pos pl pb).le)
  linarith only [low,entropy_cap bd pb pt,u,k]
end Exchange
end CutOverlaps.History.Junction
end
