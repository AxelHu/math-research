import CutOverlaps.JunctionDirections

/-! A positive fraction of one scalar loss is saved on at least one
member of a robust finite orbit chart. Strictness is used only once. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

open Views
variable {v : E}

/-- Strict non-saturation along all larger invariant subspaces. -/
def StrictAt (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) : Prop :=
  ∀ U, S.stable p U → W < U →
    S.D p W < dimension U - dimension W + S.D p U

/-- A robust certificate, with the density budget chosen last.
The ambient word list and the angle are fixed before the reference law. -/
def Saves (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (v : E)
    (δ c : ℝ) (L : Finset (List A)) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ᶠ t : ℝ in atTop, ∀ ν : Measure E, IsProbabilityMeasure ν →
    ν ≤ ENNReal.ofReal C • S.measure p → ∀ f : List A → E,
    (∀ w ∈ L, ‖f w‖ ≤ 1 ∧ dist (S.unturn w v) (f w) ≤ δ) →
    ∃ w ∈ L, Views.deficit ν W (plus W (f w)) t ≤ (1-c)*t

end Similarities

namespace IntegrableWords
open Similarities Views
variable (d : IntegrableWords p S)
include d

theorem savings {v : E} (w : S.stable p W) (strict : S.StrictAt p W)
    (hv : v ∈ S.axes p W) :
    ∃ (δ c : ℝ) (L : Finset (List A)), 0 < δ ∧ 0 < c ∧ S.Saves p W v δ c L := by
  obtain ⟨V,hV,l,chart⟩ := orbit_chart d.carrier_stable w hv
  let r := dimension V - dimension W
  have pr : 0 < r := sub_pos.mpr (Nat.cast_lt.mpr
    (Submodule.finrank_lt_finrank_of_lt l))
  let η := (r + S.D p V - S.D p W)/4
  have pe : 0 < η := div_pos (sub_pos.mpr (strict V hV l)) (by norm_num)
  obtain ⟨ε,pε,ne⟩ := d.near_entropy hV (sub_lt_self _ pe)
  obtain ⟨δ,b,L,pδ,bu⟩ := chart.budget ε pε
  refine ⟨δ,η/r,L,pδ,div_pos pe pr,?_⟩
  intro C pc
  have sm := (tendsto_const_nhds (x := b)).div_atTop (tendsto_id (x := atTop))
  filter_upwards [ne C pc,d.projected_ceil w pc pe,sm.eventually_lt_const pe,
    eventually_gt_atTop (0:ℝ)] with t floor ceil small pt
  intro ν i h f hf
  obtain ⟨U,_,near,u⟩ := bu f hf
  obtain ⟨R,bd⟩ := d.domination h
  by_contra! miss
  have a := u ν i R bd t ((1-η/r)*t) (fun j hj => (miss j hj).le)
  have b₁ := floor U near ν i h
  have b₂ := ceil ν i h
  rw [id_eq,div_lt_iff₀ pt] at small
  have eq : r*(1-η/r) = r-η := by rw [mul_sub,mul_one,mul_div_cancel₀ _ pr.ne']
  change r * ((1-η/r)*t) ≤ Views.rate ν W t - Views.rate ν U t + b at a
  rw [←mul_assoc,eq] at a
  change (S.D p V - η)*t ≤ Views.rate ν U t at b₁
  unfold η at a b₁ b₂ small
  linarith only [a,b₁,b₂,small]

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! A finite menu of target rotations covering every line, even in a
proper carrier. Only the final scale threshold depends on domination. -/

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

open Views

theorem simultaneous (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) :
    ∃ (ε c : ℝ) (L : Finset (List A)), 0 < ε ∧ 0 < c ∧
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ t : ℝ in atTop, ∀ ν : Measure E, IsProbabilityMeasure ν →
    ν ≤ ENNReal.ofReal C • S.measure p → ∀ v ∈ S.axes p W, ∀ u : List A → List A,
    (∀ w ∈ L, ∀ x, ‖x‖ ≤ 1 → dist (S.unturn (u w) x) (S.unturn w x) ≤ ε) →
    ∃ i ∈ L, Views.deficit ν W (plus W (S.unturn (u i) v)) t ≤ (1-c)*t := by
  let X := S.axes p W
  choose δ c L ok using fun v : X => d.savings w strict v.property
  let U := fun v : X => Metric.ball v.val (δ v / 2)
  have cover : X ⊆ ⋃ v : X, U v := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (ok _).1)⟩
  obtain ⟨I,sub⟩ := (S.axes_compact p W).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) cover
  obtain ⟨v,hv,_⟩ := another (S := S) (p := p) l le_rfl
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp (sub hv)
  have ne : I.Nonempty := ⟨a,ha⟩
  obtain ⟨i,_,small⟩ := I.exists_min_image δ ne
  obtain ⟨j,_,cheap⟩ := I.exists_min_image c ne
  refine ⟨δ i / 2,c j,I.biUnion L,half_pos (ok i).1,(ok j).2.1,?_⟩
  intro C pc
  have ev := I.eventually_all.mpr fun v _ => (ok v).2.2 C pc
  filter_upwards [ev,eventually_ge_atTop (0:ℝ)] with t et pt
  intro ν hν le y hy u near
  obtain ⟨x,hx,r⟩ := mem_iUnion₂.mp (sub hy)
  have b : dist x.val y < δ x / 2 := (dist_comm _ _).trans_lt (Metric.mem_ball.mp r)
  have m : ∀ w ∈ L x, ‖S.unturn (u w) y‖ ≤ 1 ∧
      dist (S.unturn w x.val) (S.unturn (u w) y) ≤ δ x := by
    intro w hw
    have n := near w (Finset.mem_biUnion.mpr ⟨_,hx,hw⟩) y hy.2.2.le
    refine ⟨(S.unturn_norm _ _).le.trans hy.2.2.le,?_⟩
    refine (dist_triangle _ (S.unturn w y) _).trans ?_
    rw [S.unturn_dist,dist_comm (S.unturn w y)]
    linarith only [b,n,small x hx]
  obtain ⟨i,hi,e⟩ := et x hx ν hν le (fun w => S.unturn (u w) y) m
  exact ⟨i,Finset.mem_biUnion.mpr ⟨_,hx,hi⟩,e.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (cheap x hx)) pt)⟩

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Transporting the selected line estimate from a common reference
law to a genuine positive component of each posterior. -/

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

variable {ν : Measure E} [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] in
theorem word_map_m (S : Similarities A E) (u : List A) : Measurable (points S.f u) := by
  have l : LipschitzWith ⟨Trip.factor S.ρ u,(Trip.factor_pos S.pos u).le⟩ (points S.f u) :=
    LipschitzWith.of_dist_le_mul (fun x y => (S.multiply u x y).le)
  exact l.continuous.measurable

def rotationFee (S : Similarities A E) (u : List A) :=
  Mesh.adjust E |Real.log (Trip.factor S.ρ u)|

theorem cost_transport (S : Similarities A E) (bd : Mesh.Bounded ν R)
    (u : List A) (V : Submodule ℝ E) (t : ℝ) :
    |Views.rate (ν.map (points S.f u)) (planes S.f u V) t - Views.rate ν V t| ≤
      S.rotationFee u := by
  let f := points S.f u
  have m : MeasurePreserving f ν (ν.map f) := ⟨S.word_map_m u,rfl⟩
  let J := planes S.f u V
  have c := (Mesh.change_grid (proj V).continuous.measurable
    ((proj J).continuous.measurable.comp m.measurable) t t (Views.finite bd V t)
    (ae_of_all _ fun x => mem_univ x) (Trip.factor_pos S.pos u)
    (fun x _ y _ => S.transported u V x y)).2
  rw [sub_self,zero_add] at c
  rw [Views.rate_eq,Views.rate_eq,←Report.h_pull m]
  exact c

theorem loss_transport (bd : Mesh.Bounded ν R)
    (h : S.stable p (S.carrier p).direction) (w : S.stable p W)
    (u : List A) (hv : v ∈ S.axes p W) (t : ℝ) :
    Views.deficit (ν.map (points S.f u)) W (plus W v) t ≤
      Views.deficit ν W (plus W (S.unturn u v)) t + 2*S.rotationFee u := by
  have a := (abs_le.mp (S.cost_transport bd u W t)).2
  have b := (abs_le.mp (S.cost_transport bd u (plus W (S.unturn u v)) t)).1
  rw [fixed_word w] at a
  rw [plane_axis u w hv (unturn_axis h w hv u)] at b
  unfold Views.deficit
  linarith only [a,b]

end Similarities

namespace IntegrableWords
open Similarities Views
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable (d : IntegrableWords p S)
include d

theorem common_components (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ (D : Set (Stream A)) (c δ : ℝ), MeasurableSet D ∧ 0 < p.pasts.real D ∧
      0 < c ∧ 0 < δ ∧
      ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂p.pasts, z ∈ D → ∀ J ∈ S.Lines p W,
      ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ENNReal.ofReal c • ν ≤ S.pointLaw p z ∧
        Views.deficit ν W J t ≤ (1-δ)*t := by
  obtain ⟨ε,q,L,pe,pq,uniform⟩ := d.simultaneous w l strict
  obtain ⟨u,D,c,C,md,pd,pc,pC,approx,pieces⟩ := bridges L ε pe
  have fee : ∀ᶠ t : ℝ in atTop, ∀ i ∈ L, 2*S.rotationFee (u i) ≤ q/2*t := by
    apply L.eventually_all.mpr
    intro i _
    exact (tendsto_id.const_mul_atTop (half_pos pq)).eventually (eventually_ge_atTop _)
  refine ⟨D,c,q/2,md,pd,pc,half_pos pq,?_⟩
  filter_upwards [uniform C pC.le,fee] with t ht ft
  filter_upwards [pieces] with z hz
  intro hD J hj
  obtain ⟨ν,i,le,sub⟩ := hz hD
  obtain ⟨v,hv,rfl⟩ := is_axis hj
  obtain ⟨j,hj,r⟩ := ht ν i le v hv u approx
  obtain ⟨R,bd⟩ := d.domination le
  refine ⟨_,Measure.isProbabilityMeasure_map (S.word_map_m _).aemeasurable,sub j hj,?_⟩
  apply (loss_transport bd d.carrier_stable w (u j) hv t).trans
  linarith only [r,ft j hj]

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Extracting a positive component without a reverse domination
hypothesis, and comparing its empirical cost to its entropy. -/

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

variable {τ : Measure E} [IsProbabilityMeasure ν]

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] in
theorem split_component (ha : 0 < a) (ub : a < 1)
    (e : ENNReal.ofReal a • ν ≤ μ) :
    ∃ τ : Measure E, IsProbabilityMeasure τ ∧
      μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • τ := by
  let n := ENNReal.ofReal a • ν
  haveI : IsFiniteMeasure (ENNReal.ofReal a • ν) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let b := ENNReal.ofReal (1-a)
  have pb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ub)).ne'
  have fb : b ≠ ∞ := ENNReal.ofReal_ne_top
  let τ := b⁻¹ • (μ - n)
  refine ⟨τ,⟨?_⟩,?_⟩
  · change (b⁻¹ • (μ - ENNReal.ofReal a • ν)) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.sub_apply MeasurableSet.univ e,
      measure_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ ha.le,ENNReal.ofReal_one]
    exact ENNReal.inv_mul_cancel pb fb
  change μ = n + b • b⁻¹ • (μ - n)
  rw [smul_smul,ENNReal.mul_inv_cancel pb fb,one_smul,add_comm]
  exact (Measure.sub_add_cancel_of_le e).symm

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem dominated (ha : 0 < a) (e : ENNReal.ofReal a • ν ≤ μ) :
    ν ≤ ENNReal.ofReal a⁻¹ • μ := by
  rw [ENNReal.ofReal_inv_of_pos ha]
  intro s
  have h := e s
  rw [Measure.smul_apply,smul_eq_mul] at h ⊢
  apply le_trans _ (mul_le_mul_right h (ENNReal.ofReal a)⁻¹)
  exact (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top).symm.le

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [BorelSpace E] [FiniteDimensional ℝ E]
    [InnerProductSpace ℝ E] in
theorem bounded_sub (bd : Mesh.Bounded μ R) (ha : 0 < a) (e : ENNReal.ofReal a • ν ≤ μ) :
    Mesh.Bounded ν R := by
  have ac : ν ≪ μ := (Measure.absolutelyContinuous_of_le (dominated ha e)).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  exact ⟨bd.1,ac.ae_le bd.2⟩

theorem component_cost (bd : Mesh.Bounded μ R) (ha : 0 < a) (ub : a ≤ 1)
    (e : ENNReal.ofReal a • ν ≤ μ) (V : Submodule ℝ E) (t : ℝ) :
    let H := ∫ x, Mesh.cost (μ.map (proj V)) t x ∂ν.map (proj V)
    H - Real.log a⁻¹ ≤ Views.rate ν V t ∧ Views.rate ν V t ≤ H := by
  have m := (proj V).continuous.measurable
  have h := Measure.map_mono (dominated ha e) m
  rw [Measure.map_smul] at h
  haveI : IsProbabilityMeasure (ν.map (proj V)) := Measure.isProbabilityMeasure_map m.aemeasurable
  haveI : IsProbabilityMeasure (μ.map (proj V)) := Measure.isProbabilityMeasure_map m.aemeasurable
  exact Mesh.cross (bounded_map bd V) ((one_le_inv₀ ha).mpr ub) h t

end Views

end CutOverlaps.History.Junction
end

/-! Mixture loss bounds for projected entropy. The price of the
component index is its binary entropy in natural units. -/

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

variable {τ : Measure E} [IsProbabilityMeasure ν]

def bit (a : ℝ) := a * Real.log a⁻¹ + (1-a)*Real.log (1-a)⁻¹

variable [IsProbabilityMeasure τ]

theorem mix (bd : Mesh.Bounded μ R) (ha : 0 < a) (ub : a < 1)
    (e : μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • τ)
    (V : Submodule ℝ E) (t : ℝ) :
    a * rate ν V t + (1-a)*rate τ V t ≤ rate μ V t ∧
    rate μ V t ≤ a * rate ν V t + (1-a)*rate τ V t + bit a := by
  have h : ENNReal.ofReal a • ν ≤ μ := by rw [e]; exact Measure.le_add_right le_rfl
  have k : ENNReal.ofReal (1-a) • τ ≤ μ := by rw [e]; exact Measure.le_add_left le_rfl
  have hb := sub_pos.mpr ub
  have u := component_cost bd ha ub.le h V t
  have v := component_cost bd hb (sub_le_self _ ha.le) k V t
  have m := (proj V).continuous.measurable
  haveI : IsProbabilityMeasure (μ.map (proj V)) := Measure.isProbabilityMeasure_map m.aemeasurable
  have b : μ.map (proj V) = ENNReal.ofReal a • ν.map (proj V) +
      ENNReal.ofReal (1-a) • τ.map (proj V) := by
    rw [e,Measure.map_add _ _ m,Measure.map_smul,Measure.map_smul]
  let f := Mesh.cost (μ.map (proj V)) t
  have i : Integrable f (μ.map (proj V)) := (bounded_map bd V).finite t
  have eq : rate μ V t = a*(∫ y, f y ∂ν.map (proj V)) + (1-a)*(∫ y, f y ∂τ.map (proj V)) := by
    rw [b] at i
    rw [rate,←mean_cost]
    change (∫ y, f y ∂μ.map (proj V)) = _
    rw [b,integral_add_measure i.left_of_add_measure i.right_of_add_measure,
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb.le,smul_eq_mul,smul_eq_mul]
  rw [eq]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left u.2 ha.le)
    (mul_le_mul_of_nonneg_left v.2 hb.le),?_⟩
  unfold bit
  have l : a * ((∫ y, f y ∂ν.map (proj V)) - Real.log a⁻¹) ≤ a * rate ν V t :=
    mul_le_mul_of_nonneg_left u.1 ha.le
  have r : (1-a) * ((∫ y, f y ∂τ.map (proj V)) - Real.log (1-a)⁻¹) ≤
      (1-a) * rate τ V t := mul_le_mul_of_nonneg_left v.1 hb.le
  linarith only [l,r]

theorem mixture_loss (bd : Mesh.Bounded μ R) (ha : 0 < a) (ub : a < 1)
    (e : μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • τ)
    (W J : Submodule ℝ E) (t : ℝ) :
    deficit μ W J t ≤ a * deficit ν W J t + (1-a)*deficit τ W J t + bit a := by
  have x := (mix bd ha ub e W t).2
  have y := (mix bd ha ub e J t).1
  unfold deficit
  linarith only [x,y]

end Views

end CutOverlaps.History.Junction
end

/-! The one-dimensional deficit bound improves by a fixed fraction
on a positive-measure set of pasts, simultaneously for all lines. -/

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

open Views

omit d [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem all_lines {μ : Measure E} [IsProbabilityMeasure μ] {R t : ℝ}
    (bd : Bounded μ R) (pt : 0 ≤ t) {J : Submodule ℝ E} (j : J ∈ S.Lines p W) :
    Views.deficit μ W J t ≤ t + axisCost E R := by
  obtain ⟨v,h,rfl⟩ := is_axis j
  exact line_charge bd h.2.1 h.2.2 pt

theorem better_lines (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ (D : Set (Stream A)) (M q : ℝ), MeasurableSet D ∧ 0 < p.pasts.real D ∧
      0 < q ∧ ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂p.pasts, ∀ J ∈ S.Lines p W,
      Views.deficit (S.pointLaw p z) W J t ≤ t + M - D.indicator (fun _ => q*t) z := by
  obtain ⟨D,c,δ,md,pd,pc,pδ,h⟩ := d.common_components w l strict bridges
  let a := min c (1/2)
  have pa : 0 < a := lt_min pc (by norm_num)
  have ua : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R,r,b⟩ := d.bounded
  let M := max (axisCost E R) ((1-a)*axisCost E R + Views.bit a)
  refine ⟨D,M,a*δ,md,pd,mul_pos pa pδ,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht pt
  filter_upwards [ht] with z hz
  have bd : Bounded (S.pointLaw p z) R :=
    ⟨r.le,(ae_map_iff S.measurable.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ b)⟩
  intro J j
  by_cases here : z ∈ D
  · rw [Set.indicator_of_mem here]
    obtain ⟨ν,i,le,e⟩ := hz here J j
    have sub : ENNReal.ofReal a • ν ≤ S.pointLaw p z := by
      refine le_trans ?_ le
      intro U
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
    obtain ⟨τ,k,mix⟩ := split_component pa ua sub
    have f : ENNReal.ofReal (1-a) • τ ≤ S.pointLaw p z := by
      rw [mix]
      exact Measure.le_add_left le_rfl
    have g := all_lines (bounded_sub bd (sub_pos.mpr ua) f) pt j
    have am : (1-a)*axisCost E R + Views.bit a ≤ M := le_max_right _ _
    refine (mixture_loss bd pa ua mix W J t).trans ?_
    linarith only [mul_le_mul_of_nonneg_left e pa.le,
      mul_le_mul_of_nonneg_left g (sub_pos.mpr ua).le,am]
  rw [Set.indicator_of_notMem here,sub_zero]
  exact (all_lines bd pt j).trans (add_le_add le_rfl (le_max_left _ _))

omit d in
theorem grid_view (p : Law A) (S : Similarities A E) (z : Stream A)
    (V : Submodule ℝ E) (n : ℕ) :
    Views.rate (S.pointLaw p z) V (S.precision p n) = S.pastGrid p V n z := by
  rw [Views.rate,pointLaw,Measure.map_map (proj V).continuous.measurable S.measurable,
    S.pastGrid_eq,MetricFactor.conditioned,ProbabilityTheory.Kernel.map_apply _
      (S.project_m V)]
  rfl

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! The common one-block criterion for all lines. Its improvement in
mean is the product of three strictly positive quantities. -/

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

open Views

theorem pastGrid_mean (v : S.stable p V) :
    Tendsto (fun n => (∫ z, S.pastGrid p V n z ∂p.pasts) / n)
      atTop (𝓝 (Trip.chi p S.ρ * S.D p V)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (d.pastGrid_limit v)
  rw [←integral_div]
  have a := norm_integral_le_integral_norm
    (μ := p.pasts) (fun z => S.pastGrid p V n z / n - Trip.chi p S.ρ * S.D p V)
  rw [integral_sub ((d.pastGrid_int V n).div_const _) (integrable_const _),
    integral_const,probReal_univ,one_smul] at a
  simpa only [Real.norm_eq_abs] using a

theorem line_mean (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ ξ : ℝ, S.D p W - 1 < ξ ∧ S.MeanFloor p (S.Lines p W) ξ := by
  obtain ⟨D,M,q,md,pd,pq,h⟩ := d.better_lines w l strict bridges
  obtain ⟨R,r,b⟩ := d.bounded
  let s := p.pasts.real D * q
  have ps : 0 < s := mul_pos pd pq
  let ξ := S.D p W - 1 + s/2
  have pg : ξ + 1 - s < S.D p W := by unfold ξ; linarith
  have a := ((d.pastGrid_mean w).sub (d.fee_limit R)).sub
    ((tendsto_const_nhds (x := M)).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero,sub_zero] at a
  refine ⟨ξ,lt_add_of_pos_right _ (half_pos ps),?_⟩
  filter_upwards [a.eventually_const_lt (mul_lt_mul_of_pos_left pg d.positive_chi),
    d.precision_large.eventually h,eventually_gt_atTop (0:ℕ)] with n e hn pn
  let t := S.precision p n
  let P := D.indicator (fun _ => q*t)
  have ip : Integrable P p.pasts := (integrable_const _).indicator md
  have mp : Measurable P := measurable_const.indicator md
  let u := fun z => S.pastGrid p W n z - (t+M) + P z - S.pastError p R n z
  have i := (d.pastGrid_int W n).sub (integrable_const (t+M))
  have m := ((S.pastGrid_m p W n).sub_const (t+M)).add mp
  refine ⟨u,m.sub (S.pastError_m p R n),(i.add ip).sub (d.pastError_int R n),?_,?_⟩
  · unfold u
    rw [integral_sub (f := fun z => S.pastGrid p W n z - (t+M) + P z)
      (i.add ip) (d.pastError_int R n),
      integral_add (f := fun z => S.pastGrid p W n z - (t+M)) i ip,
      integral_sub (d.pastGrid_int W n) (integrable_const _),
      integral_const,probReal_univ,one_smul,d.pastError_mean]
    have z : (∫ y, P y ∂p.pasts) = p.pasts.real D * (q*t) := by
      unfold P
      rw [integral_indicator md,setIntegral_const,smul_eq_mul]
    rw [z]
    rw [←sub_div,←sub_div,lt_div_iff₀ (Nat.cast_pos.mpr pn)] at e
    unfold s at e
    unfold t precision
    linarith only [e]
  filter_upwards [hn,d.past_comparison r.le b] with z hz az
  intro J hj
  have c := hz J hj
  rw [Views.deficit,grid_view,grid_view] at c
  unfold u t P
  linarith only [c,(az n J).1]

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! The common deletion lemma for an arbitrary stable quotient and
its entire family of one-dimensional enlargements. -/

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

open Views

theorem line_deletion (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ κ C : ℝ, 0 ≤ C → κ < S.D p W - 1 + ρ →
      S.Deletion p (S.Lines p W) κ C := by
  obtain ⟨ξ,hx,h⟩ := d.line_mean w l strict bridges
  refine ⟨ξ - (S.D p W - 1),sub_pos.mpr hx,?_⟩
  intro κ C pc lt
  have lt : κ < ξ := by linarith only [lt]
  obtain ⟨ε,pe,e⟩ := d.block_deletion (lines_nonempty w l) h pc lt
  exact restrict_deletion e (fun _ j => line_allows d.carrier_stable w pe.le j)

theorem deletion (w : S.stable p W) (l : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (bridges : S.CommonPieces p) :
    ∃ ρ : ℝ, 0 < ρ ∧
    (∀ κ C : ℝ, 0 ≤ C → κ < S.D p W → S.Deletion p {W} κ C) ∧
    (∀ κ C : ℝ, 0 ≤ C → κ < S.D p W - 1 + ρ →
      S.Deletion p (S.Lines p W) κ C) := by
  obtain ⟨ρ,r,h⟩ := d.line_deletion w l strict bridges
  exact ⟨ρ,r,fun _ _ pc hk => d.invariant_deletion w pc hk,h⟩

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! The first index crossing a prescribed loss. The deterministic
clock lemmas will also be used for the reverse reading experiment. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

def hit (g : ℕ → Path A → ℝ) (t : ℝ) (x : Path A) :=
  sInf {i | t ≤ g i x}

structure Ladder (g : ℕ → Path A → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  meas : ∀ n, Measurable (g n)
  start : ∀ x, g 0 x = 0
  step : ∀ n x, g n x + a ≤ g (n+1) x

namespace Ladder
variable (q : Ladder g a)
include q

theorem add (n k : ℕ) (x : Path A) :
    g n x + k * a ≤ g (n+k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left ih a).trans (q.step _ _)

theorem lower (n : ℕ) (x : Path A) :
    n * a ≤ g n x := by simpa only [q.start,zero_add] using q.add 0 n x

theorem separates (l : i ≤ j) (x : Path A) :
    g i x + ((j:ℝ)-i) * a ≤ g j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  simpa using q.add i k x

theorem order (x : Path A) : StrictMono (fun i => g i x) :=
  strictMono_nat_of_lt_succ fun i =>
    (lt_add_of_pos_right _ q.pos).trans_le (q.step i x)

theorem reaches (t : ℝ) (x : Path A) : t ≤ g (hit g t x) x := by
  have l := (div_le_iff₀ q.pos).mp (Nat.le_ceil (t/a))
  exact Nat.sInf_mem (s := {i | t ≤ g i x}) ⟨_,l.trans (q.lower _ _)⟩

theorem first : hit g t x ≤ n ↔ t ≤ g n x := by
  exact ⟨fun l => (q.reaches t x).trans ((q.order x).monotone l),fun h =>
    Nat.sInf_le (s := {i | t ≤ g i x}) h⟩

theorem cap (t : ℝ) (x : Path A) : hit g t x ≤ ⌈t/a⌉₊ :=
  q.first.mpr (((div_le_iff₀ q.pos).mp (Nat.le_ceil _)).trans (q.lower _ _))

theorem hit_m (t : ℝ) : Measurable (hit g t) := by
  refine measurable_of_Iic ?_
  intro n
  have e : hit g t ⁻¹' Iic n = {x | t ≤ g n x} := Set.ext fun _ => q.first
  rw [e]
  exact measurableSet_le measurable_const (q.meas n)

end Ladder

end Flight

end CutOverlaps.History.Junction
end

/-! A pathwise multiplicity bound for an arbitrary subset of
prefix lengths, in either direction of reading. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

namespace Ladder
variable (q : Ladder g a)
include q

theorem count {s : Finset ℕ} (nb : 0 ≤ b) (ok : ∀ i ∈ s, g i x ∈ Icc t (t+b)) :
    (s.card:ℝ) ≤ 1 + b/a := by
  rcases s.eq_empty_or_nonempty with e|e
  · rw [e,Finset.card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg nb q.pos.le)
  let i := s.min' e
  let j := s.max' e
  have hi := s.min'_mem e
  have hj := s.max'_mem e
  have le : i ≤ j := s.le_max' _ hi
  have sub : s ⊆ Finset.Icc i j :=
    fun _ h => Finset.mem_Icc.mpr ⟨s.min'_le _ h,s.le_max' _ h⟩
  have l : (j:ℝ)-i ≤ b/a := (le_div_iff₀ q.pos).mpr (by
    linarith only [(ok _ hi).1,(ok _ hj).2,q.separates le x])
  have f : (s.card:ℝ) ≤ ((Finset.Icc i j).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  rw [Nat.card_Icc,Nat.cast_sub (le.trans (Nat.le_succ _)),Nat.cast_succ] at f
  linarith only [f,l]

theorem delay (q1 : g n x ∈ Icc t (t+b)) :
    hit g t x ≤ n ∧ n ≤ hit g t x + ⌈b/a⌉₊ := by
  have f := q.first.mpr q1.1
  refine ⟨f,?_⟩
  have l : (n:ℝ)-hit g t x ≤ b/a := (le_div_iff₀ q.pos).mpr (by
    linarith only [q1.2,q.reaches t x,q.separates f x])
  have z := sub_le_iff_le_add'.mp (l.trans (Nat.le_ceil _))
  exact_mod_cast z

end Ladder

end Flight

end CutOverlaps.History.Junction
end
