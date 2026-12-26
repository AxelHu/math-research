import CutOverlaps.RotationRepresentations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Tangent velocities are limits along every prescribed positive scale. Products add velocities. Compactness and the half-step construction show that every limiting direction of secants is such a velocity. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

def Velocity (G : Subgroup (Turn K)) (X : Endo K) :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∃ u : ℕ → G, Speed.Approach a (fun n => (u n).val) X

theorem zero (G : Subgroup (Turn K)) : Velocity G 0 := by
  intro a _ _
  refine ⟨fun _ => 1,tendsto_const_nhds,?_⟩
  have e (j : ℕ) : Speed.slope (a j) (1 : Turn K) = 0 := by
    change (a j)⁻¹ • ((1 : Endo K)-1) = 0
    rw [sub_self,smul_zero]
  exact tendsto_const_nhds.congr fun j => (e j).symm

theorem Velocity.sum (x : Velocity G X) (y : Velocity G Y) : Velocity G (X+Y) := by
  intro a pos small
  obtain ⟨u,h⟩ := x a pos small
  obtain ⟨v,k⟩ := y a pos small
  exact ⟨fun n => u n * v n,h.mul k⟩

theorem Velocity.opposite (x : Velocity G X) : Velocity G (-X) := by
  intro a pos small
  obtain ⟨u,h⟩ := x a pos small
  exact ⟨fun n => (u n)⁻¹,h.inverse⟩

theorem Velocity.scale (x : Velocity G X) (pt : 0 < t) : Velocity G (t • X) := by
  intro a pos small
  have shrink : Tendsto (fun j => t * a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using small.const_mul t
  obtain ⟨u,h⟩ := x _ (fun j => mul_pos pt (pos j)) shrink
  refine ⟨u,h.base,?_⟩
  refine ((tendsto_const_nhds (x:=t)).smul h.dir).congr ?_
  intro j
  change t • Speed.slope (t * a j) _ = Speed.slope (a j) _
  rw [Speed.slope,Speed.slope,smul_smul,mul_inv,←mul_assoc,mul_inv_cancel₀ pt.ne',one_mul]

def tangent (G : Subgroup (Turn K)) : Submodule ℝ (Endo K) where
  carrier := {X | Velocity G X}
  zero_mem' := zero G
  add_mem' := fun hx hy => Velocity.sum hx hy
  smul_mem' := by
    intro t X x
    change Velocity G X at x
    change Velocity G (t • X)
    rcases lt_trichotomy t 0 with neg|eq|pos
    · have h := (x.scale (neg_pos.mpr neg)).opposite
      have id : -((-t) • X) = t • X := (congrArg Neg.neg (neg_smul t X)).trans (neg_neg _)
      exact (congrArg (Velocity G) id).mp h
    · subst t
      exact (congrArg (Velocity G) (zero_smul ℝ X)).mpr (zero G)
    exact x.scale pos

theorem limits [CompactSpace G] {u : ℕ → G}
    (pos : ∀ n, 0 < Rotor.step (u n).val)
    (small : Tendsto (fun n => Rotor.step (u n).val) atTop (𝓝 0))
    (lim : Tendsto (fun n => Rotor.direction (u n).val) atTop (𝓝 X)) :
    X ∈ tangent G := by
  have unit : ‖X‖ = 1 := tendsto_nhds_unique lim.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (pos i)).symm)
  have half : Velocity G ((2:ℝ)⁻¹ • X) := by
    intro a pa ha
    obtain ⟨v,_,h⟩ := Speed.half (CompactTurn.reach pos small lim) unit pa ha
    exact ⟨v,h⟩
  have eq : (2:ℝ) • ((2:ℝ)⁻¹ • X) = X := smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _
  exact eq ▸ half.scale (by norm_num : (0:ℝ) < 2)

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! Compare lower and upper section bounds of a measurable incidence relation by double integration. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem slice {P : Set A} (hp : MeasurableSet P) {T : Set B} (ν : Measure B)
    {f : B → A} (hf : Measurable f) :
    (∫ y in T, P.indicator (1 : A → ℝ) (f y) ∂ν) = ν.real (f ⁻¹' P ∩ T) := by
  have eq : (fun y => P.indicator (1 : A → ℝ) (f y)) =
      (f ⁻¹' P).indicator (1 : B → ℝ) := by
    funext y
    exact (indicator_comp_right (s:=P) (g:=(1 : A → ℝ)) (x:=y) f).symm
  rw [eq,integral_indicator_one (hp.preimage hf),measureReal_restrict_apply (hp.preimage hf)]

theorem compare (μ : Measure A) (ν : Measure B)
    {S : Set A} {T : Set B} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (fs : μ S ≠ ⊤) (ft : ν T ≠ ⊤) {P : Set (A × B)} (hp : MeasurableSet P)
    {l h : ℝ}
    (low : ∀ x ∈ S, l ≤ ν.real ((Prod.mk x) ⁻¹' P ∩ T))
    (high : ∀ y ∈ T, μ.real ((fun x => (x,y)) ⁻¹' P ∩ S) ≤ h) :
    μ.real S * l ≤ ν.real T * h := by
  letI := isFiniteMeasure_restrict.mpr fs
  letI := isFiniteMeasure_restrict.mpr ft
  let F := P.indicator (1 : A × B → ℝ)
  have hi : Integrable F ((μ.restrict S).prod (ν.restrict T)) :=
    (integrable_const (1:ℝ)).indicator hp
  calc
    μ.real S * l = ∫ _x in S, l ∂μ := (setIntegral_const _).symm
    _ ≤ ∫ x in S, ∫ y in T, F (x,y) ∂ν ∂μ := by
      refine setIntegral_mono_on (integrable_const l) hi.integral_prod_left hs fun x hx => ?_
      exact (low x hx).trans_eq (slice hp ν measurable_prodMk_left).symm
    _ = ∫ y in T, ∫ x in S, F (x,y) ∂μ ∂ν :=
      integral_integral_swap (f:=fun x y => F (x,y)) hi
    _ ≤ ∫ _y in T, h ∂ν := by
      refine setIntegral_mono_on hi.integral_prod_right (integrable_const h) ht fun y hy => ?_
      exact (slice hp μ (measurable_prodMk_right (y:=y))).trans_le (high y hy)
    _ = ν.real T * h := setIntegral_const _

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! Project ambient matrices onto the tangent space along any fixed complement. The projection need not be orthogonal. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def projection (V : Submodule ℝ E) : E →L[ℝ] V :=
  (V.linearProjOfIsCompl _ V.exists_isCompl.choose_spec).toContinuousLinearMap

section OpNorm
omit [FiniteDimensional ℝ E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def amount (f : E →L[ℝ] F) := ‖f‖

theorem amount_nonneg (f : E →L[ℝ] F) : 0 ≤ amount f := norm_nonneg _

theorem controls (f : E →L[ℝ] F) (x : E) : ‖f x‖ ≤ amount f * ‖x‖ :=
  f.le_opNorm _

end OpNorm

def cost (V : Submodule ℝ E) := amount (E:=E) (F:=V) (projection V)

theorem nonneg (V : Submodule ℝ E) : 0 ≤ cost V :=
  amount_nonneg (E:=E) (F:=V) (projection V)

theorem projection_bound (V : Submodule ℝ E) (x : E) :
    ‖projection V x‖ ≤ cost V * ‖x‖ :=
  controls (E:=E) (F:=V) (projection V) x

theorem projection_fixed (V : Submodule ℝ E) (x : V) : projection V x.val = x :=
  Submodule.linearProjOfIsCompl_apply_left V.exists_isCompl.choose_spec x

end Projection

def project (G : Subgroup (Turn K)) := projection (tangent G)

theorem fixed (x : tangent G) : project G x.val = x :=
  projection_fixed (tangent G) x

def coord (u : G) : tangent G :=
  project G (Rotor.matrix u.val - 1)

theorem origin : coord (1:G) = 0 := by
  change project G ((1:Endo K) - 1) = 0
  rw [sub_self,map_zero]

theorem diff (u v : G) :
    coord u - coord v = project G (Rotor.matrix u.val - Rotor.matrix v.val) := by
  rw [coord,coord,←(project G).map_sub,sub_sub_sub_cancel_right]

theorem ambient (u v : G) :
    dist u v = ‖Rotor.matrix u.val - Rotor.matrix v.val‖ :=
  dist_eq_norm (Rotor.matrix u.val) (Rotor.matrix v.val)

theorem upper (u v : G) : dist (coord u) (coord v) ≤ cost (tangent G) * dist u v := by
  rw [show dist (coord u) (coord v) = ‖coord u - coord v‖ from dist_eq_norm (coord u) (coord v),diff,ambient]
  exact projection_bound _ _

theorem continuous (G : Subgroup (Turn K)) : Continuous (@coord K _ G) :=
  (project G).continuous.comp (((matrix_isometry (K:=K)).continuous.comp (continuous_subtype_val (p:=fun u => u ∈ G))).sub
    continuous_const)

theorem multiply (u v : G) :
    Rotor.matrix (u*v).val - Rotor.matrix v.val =
      (Rotor.matrix u.val - (1:Endo K)) * Rotor.matrix v.val := by
  rw [sub_mul,one_mul]
  rfl

theorem scale (u v : G) (t : ℝ) :
    project G (Speed.slope t u.val * Rotor.matrix v.val) =
      t⁻¹ • (coord (u*v) - coord v) := by
  rw [Speed.slope,Speed.scale_left,map_smul,diff,multiply]

theorem chord (u v : G) :
    project G (Rotor.direction (u*v⁻¹).val * Rotor.matrix v.val) =
      (dist u v)⁻¹ • (coord u - coord v) := by
  have step : Rotor.step (u*v⁻¹).val = dist u v := Rotor.step_quotient u.val v.val
  have h := scale (u*v⁻¹) v (dist u v)
  rw [inv_mul_cancel_right] at h
  rw [Rotor.direction,step]
  exact h

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! Auxiliary measure facts, including the zero-dimensional case. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {o : A} {f : A → E} {L b a r : ℝ}

theorem positive {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (x : X) {r : ℝ} (p : 0 < r) : 0 < m.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos m x p).ne' measure_ball_lt_top.ne

theorem euclidean (x : E) (p : 0 < r) :
    ν.real (ball x r) = r ^ finrank ℝ E * ν.real (ball 0 1) := by
  rw [measureReal_def,ν.addHaar_ball_of_pos x p,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (pow_nonneg p.le _)]
  rfl

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! The projection cannot collapse pairs of nearby rotations. A sequence of counterexamples would yield a unit secant in the tangent space with small projection. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

theorem impossible [CompactSpace G] (u v : ℕ → G)
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 1))
    (bad : ∀ j, 2 * dist (coord (u j)) (coord (v j)) < dist (u j) (v j)) :
    False := by
  let w j := u j * (v j)⁻¹
  have size (j : ℕ) : Rotor.step (w j).val = dist (u j) (v j) :=
    Rotor.step_quotient (u j).val (v j).val
  have pos (j : ℕ) : 0 < Rotor.step (w j).val := by
    rw [size]
    exact lt_of_le_of_lt (by positivity) (bad j)
  have small : Tendsto (fun j => Rotor.step (w j).val) atTop (𝓝 0) := by
    simp_rw [size]
    simpa only [dist_self] using hu.dist hv
  have bound (j : ℕ) : Rotor.direction (w j).val ∈ closedBall (0 : Endo K) 1 := by
    rw [mem_closedBall,dist_zero_right,direction_norm (pos j)]
  obtain ⟨X,_,a,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have lim' : Tendsto (fun j => Rotor.direction (w (a j)).val) atTop (𝓝 X) := lim
  have unit : ‖X‖ = 1 := tendsto_nhds_unique lim'.norm
    (tendsto_const_nhds.congr fun j => (direction_norm (pos (a j))).symm)
  have mem := limits (G:=G) (u:=w ∘ a) (fun j => pos (a j)) (small.comp inc.tendsto_atTop) lim'
  have lift : Tendsto (fun j => Rotor.matrix (v (a j)).val) atTop (𝓝 (1:Endo K)) :=
    ((matrix_isometry (K:=K)).continuous.tendsto (1:Turn K)).comp
      ((continuous_subtype_val.tendsto (1:G)).comp (hv.comp inc.tendsto_atTop))
  have turn := lim'.mul lift
  rw [mul_one] at turn
  have limit := ((project G).continuous.tendsto _).comp turn
  have loss : ‖project G X‖ ≤ 1/2 := by
    refine le_of_tendsto' limit.norm fun j => ?_
    change ‖project G (Rotor.direction (u (a j)*(v (a j))⁻¹).val * Rotor.matrix (v (a j)).val)‖ ≤ _
    have p : 0 < dist (u (a j)) (v (a j)) := (pos (a j)).trans_eq (size (a j))
    have eq : dist (coord (u (a j))) (coord (v (a j))) = ‖coord (u (a j)) - coord (v (a j))‖ :=
      dist_eq_norm (coord (u (a j))) (coord (v (a j)))
    rw [chord,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,←eq,
      inv_mul_le_iff₀ p]
    linarith only [bad (a j)]
  change ‖project G (⟨X,mem⟩ : tangent G).val‖ ≤ _ at loss
  rw [fixed] at loss
  change ‖X‖ ≤ _ at loss
  linarith only [loss,unit]

theorem local_lower (G : Subgroup (Turn K)) [CompactSpace G] :
    ∃ b > (0:ℝ), ∀ u ∈ closedBall (1:G) b, ∀ v ∈ closedBall (1:G) b,
      dist u v ≤ 2 * dist (coord u) (coord v) := by
  by_contra! fail
  choose u hu v hv low using fun n : ℕ => fail (1 / ((n:ℝ)+1)) (by positivity)
  refine impossible u v ?_ ?_ low
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hu n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => mem_closedBall.mp (hv n))
    tendsto_one_div_add_atTop_nhds_zero_nat

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! A nonzero residual in the tangent space yields a strictly shorter move. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

theorem descent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y b b' : E} (h : ‖y-(x-b)‖ < ‖x-b‖) (p : 0 < t) (q : t ≤ 1)
    (e : b'-b = t • y) : dist b' x < dist b x := by
  have id : b' - x = t • (y-(x-b)) - (1-t) • (x-b) := by
    rw [smul_sub,sub_smul,one_smul,←e]
    abel
  rw [dist_eq_norm,id,dist_comm b,dist_eq_norm]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg (sub_nonneg.mpr q)]
  nlinarith only [mul_lt_mul_of_pos_left h p]

theorem error (g : G) (x : tangent G) :
    ‖project G (x.val * Rotor.matrix g.val) - x‖ ≤
      cost (tangent G) * dist g 1 * ‖x‖ := by
  have eq : project G (x.val * Rotor.matrix g.val) - x =
      project G (x.val * (Rotor.matrix g.val - 1)) := by
    rw [mul_sub,mul_one,(project G).map_sub,fixed]
  rw [eq,ambient]
  refine (projection_bound _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (nonneg _)).trans ?_
  change cost (tangent G) * (‖x‖ * ‖Rotor.matrix g.val - 1‖) ≤
    cost (tangent G) * ‖Rotor.matrix g.val - 1‖ * ‖x‖
  exact le_of_eq (by ring)

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! A ball in the image gives the upper bound for every positive scale. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {o : A} {f : A → E} {L b a r : ℝ}

include ν in
theorem major (same : ∀ x : A, ∀ r : ℝ, μ.real (ball x r) = μ.real (ball o r))
    (ct : Continuous f) (pL : 0 < L)
    (lip : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
    (pa : 0 < a) (full : ball 0 a ⊆ range f) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), μ.real (ball o r) ≤ C * r ^ finrank ℝ E := by
  let T := ball (0:E) a
  have t : 0 < ν.real T := positive ν 0 pa
  let V := ν.real (ball (0:E) 1)
  have pv : 0 < V := positive ν 0 zero_lt_one
  let d := finrank ℝ E
  refine ⟨L ^ d * V / ν.real T,by positivity,?_⟩
  intro r pr
  let P := {z : E × A | dist (f z.2) z.1 < L*r}
  have hp : MeasurableSet P :=
    (isOpen_lt ((ct.comp continuous_snd).dist continuous_fst) continuous_const).measurableSet
  have low (y : E) (hy : y ∈ T) :
      μ.real (ball o r) ≤ μ.real ((Prod.mk y) ⁻¹' P ∩ univ) := by
    obtain ⟨x,rfl⟩ := full hy
    rw [←same x r,inter_univ]
    refine measureReal_mono ?_
    intro g hg
    exact (lip g x).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hg) pL)
  have high (g : A) (_hg : g ∈ (univ : Set A)) :
      ν.real ((fun y => (y,g)) ⁻¹' P ∩ T) ≤ (L*r) ^ d * V := by
    rw [show (L*r) ^ d * V = ν.real (ball (f g) (L*r)) from
      (euclidean ν (f g) (mul_pos pL pr)).symm]
    refine measureReal_mono ?_ measure_ball_lt_top.ne
    intro y hy
    exact mem_ball.mpr ((dist_comm _ _).trans_lt hy.1)
  have bound := compare ν μ measurableSet_ball MeasurableSet.univ
    measure_ball_lt_top.ne (measure_ne_top _ _) hp low high
  rw [probReal_univ,one_mul,mul_pow] at bound
  apply (mul_le_mul_iff_right₀ t).mp
  refine bound.trans_eq ?_
  change L ^ d * r ^ d * V = ν.real T * (L ^ d * V / ν.real T * r ^ d)
  field_simp

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! On the coordinate patch the inverse Lipschitz inequality controls the diameter of each fibre. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {o : A} {f : A → E} {L b a r : ℝ}

include ν in
theorem minor [μ.IsOpenPosMeasure] (same : ∀ x : A, ∀ r : ℝ, μ.real (ball x r) = μ.real (ball o r))
    (ct : Continuous f) (origin : f o = 0) (pL : 0 < L)
    (lip : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (pb : 0 < b)
    (anti : ∀ x ∈ closedBall o b, ∀ y ∈ closedBall o b, dist x y ≤ 2 * dist (f x) (f y)) :
    ∃ c > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, c * r ^ finrank ℝ E ≤ μ.real (ball o r) := by
  let S := ball o b
  let T := ball (0:E) (L*b+1)
  have s : 0 < μ.real S := positive μ o pb
  have t : 0 < ν.real T := positive ν 0 (by positivity)
  let V := ν.real (ball (0:E) 1)
  have pv : 0 < V := positive ν 0 zero_lt_one
  let d := finrank ℝ E
  refine ⟨μ.real S * (1/4:ℝ)^d * V / ν.real T,by positivity,?_⟩
  rintro r ⟨pr,hr⟩
  let P := {z : A × E | dist (f z.1) z.2 < (1/4)*r}
  have hp : MeasurableSet P :=
    (isOpen_lt ((ct.comp continuous_fst).dist continuous_snd) continuous_const).measurableSet
  have low (g : A) (hg : g ∈ S) :
      ((1/4)*r) ^ d * V ≤ ν.real ((Prod.mk g) ⁻¹' P ∩ T) := by
    rw [show ((1/4)*r) ^ d * V = ν.real (ball (f g) ((1/4)*r)) from
      (euclidean ν (f g) (by positivity : 0 < (1/4)*r)).symm]
    refine measureReal_mono ?_ (ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top))
    intro y hy
    have close := mem_ball.mp hy
    refine ⟨(dist_comm _ _).trans_lt close,mem_ball.mpr ?_⟩
    have center := (lip g o).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hg) pL)
    rw [origin] at center
    linarith only [dist_triangle y (f g) 0,center,close,hr]
  have high (y : E) (_hy : y ∈ T) :
      μ.real ((fun x => (x,y)) ⁻¹' P ∩ S) ≤ μ.real (ball o r) := by
    rcases eq_empty_or_nonempty ((fun x => (x,y)) ⁻¹' P ∩ S) with empty|⟨g,hg,hgs⟩
    · rw [empty,measureReal_empty]
      exact measureReal_nonneg
    rw [←same g r]
    refine measureReal_mono ?_
    rintro x ⟨hx,hxs⟩
    change dist (f x) y < (1/4)*r at hx
    change dist (f g) y < (1/4)*r at hg
    refine mem_ball.mpr ((anti x (ball_subset_closedBall hxs) g
      (ball_subset_closedBall hgs)).trans_lt ?_)
    linarith only [hx,hg,dist_triangle_right (f x) (f g) y]
  have bound := compare μ ν measurableSet_ball measurableSet_ball (measure_ne_top _ _)
    measure_ball_lt_top.ne hp low high
  rw [mul_pow] at bound
  apply (mul_le_mul_iff_right₀ t).mp
  refine le_trans (le_of_eq ?_) bound
  change ν.real T * (μ.real S * (1/4:ℝ)^d * V / ν.real T * r ^ d) =
    μ.real S * ((1/4:ℝ)^d * r ^ d * V)
  field_simp

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! A nearest projected point cannot lie strictly inside the chart unless its residual is zero. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

theorem improve {g : G} {b : ℝ} (gb : dist g 1 < b)
    (small : cost (tangent G) * dist g 1 < 1) {x : tangent G} (ne : x ≠ coord g) :
    ∃ v ∈ closedBall (1:G) b, dist (coord v) x < dist (coord g) x := by
  let X := x - coord g
  have pos : 0 < ‖X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have pt (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have real : Velocity G X.val := X.property
  obtain ⟨u,h⟩ := real t pt ht
  have conv : Tendsto u atTop (𝓝 (1:G)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb := tendsto_iff_dist_tendsto_zero.mp h.base
    exact hb
  have stay : ∀ᶠ j in atTop, u j * g ∈ ball (1:G) b := by
    have move := conv.mul_const g
    rw [one_mul] at move
    exact move.eventually (isOpen_ball.mem_nhds (mem_ball.mpr gb))
  let y j := project G (Speed.slope (t j) (u j).val * Rotor.matrix g.val)
  have near : ∀ᶠ j in atTop, ‖y j - X‖ < ‖X‖ := by
    have lim : Tendsto y atTop (𝓝 (project G (X.val * Rotor.matrix g.val))) :=
      ((project G).continuous.tendsto _).comp (h.dir.mul_const (Rotor.matrix g.val))
    apply (lim.sub_const X).norm.eventually (gt_mem_nhds _)
    exact (error g X).trans_lt (by simpa using mul_lt_mul_of_pos_right small pos)
  obtain ⟨i,ok,close,lt⟩ := (stay.and (near.and (ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 from zero_lt_one))))).exists
  refine ⟨u i*g,ball_subset_closedBall ok,descent close (pt i) lt.le ?_⟩
  dsimp only [y]
  rw [scale]
  exact (smul_inv_smul₀ (pt i).ne' _).symm

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! In a homogeneous compact metric space a single coordinate patch suffices. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem regular {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {o : A} {f : A → E} {L b a : ℝ}
    (same : ∀ x : A, ∀ r : ℝ, μ.real (ball x r) = μ.real (ball o r))
    (ct : Continuous f) (start : f o = 0) (pL : 0 < L)
    (lip : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
    (pb : 0 < b) (anti : ∀ x ∈ closedBall o b, ∀ y ∈ closedBall o b,
        dist x y ≤ 2 * dist (f x) (f y)) (pa : 0 < a) (full : ball 0 a ⊆ range f) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), (∀ r ∈ Ioc (0:ℝ) 1, c * r ^ finrank ℝ E ≤ μ.real (ball o r)) ∧
      ∀ r > (0:ℝ), μ.real (ball o r) ≤ C * r ^ finrank ℝ E := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨c,pc,lo⟩ := minor μ Measure.addHaar same ct start pL lip pb anti
  obtain ⟨C,pC,hi⟩ := major μ Measure.addHaar same ct pL lip pa full
  exact ⟨c,pc,C,pC,lo,hi⟩

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! Projection onto the space of velocities covers a whole tangent ball. In particular finite groups, with zero tangent, require no separate argument. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)} {X Y : Endo K}
    {t r : ℝ}

theorem chart (G : Subgroup (Turn K)) [CompactSpace G] :
    ∃ b > (0:ℝ), ∃ a > (0:ℝ),
      (∀ u ∈ closedBall (1:G) b, ∀ v ∈ closedBall (1:G) b,
        dist u v ≤ 2 * dist (coord u) (coord v)) ∧
      ball (0 : tangent G) a ⊆ coord '' ball (1:G) b := by
  obtain ⟨B,pB,h⟩ := local_lower G
  obtain ⟨δ,pδ,small⟩ := exists_pos_mul_lt (zero_lt_one (α:=ℝ)) (cost (tangent G))
  let b := min B δ
  have pb : 0 < b := lt_min pB pδ
  have sub : closedBall (1:G) b ⊆ closedBall 1 B := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨b,pb,b/4,by positivity,fun u hu v hv => h u (sub hu) v (sub hv),?_⟩
  intro x hx
  have hx' : dist x 0 < b/4 := mem_ball.mp hx
  have start : (1:G) ∈ closedBall 1 b := mem_closedBall_self pb.le
  have cont : Continuous (fun g : G => dist (coord g) x) :=
    (continuous G).dist continuous_const
  obtain ⟨g,hg,least⟩ := (isCompact_closedBall _ _).exists_isMinOn
    ⟨1,start⟩ cont.continuousOn
  have inside : dist g 1 < b := by
    have d := h g (sub hg) 1 (sub start)
    have m : dist (coord g) x ≤ dist (coord (1:G)) x := least start
    rw [origin] at d m
    rw [dist_comm 0] at m
    linarith only [d,m,dist_triangle (coord g) x 0,hx']
  have ok : cost (tangent G) * dist g 1 < 1 :=
    (mul_le_mul_of_nonneg_left (inside.le.trans (min_le_right _ _)) (nonneg _)).trans_lt small
  refine ⟨g,mem_ball.mpr inside,?_⟩
  by_contra ne
  obtain ⟨v,hv,less⟩ := improve inside ok (Ne.symm ne)
  exact less.not_ge (least hv)

end Gauge
end CutOverlaps.Dictionary.MetricCode
end

/-! Two-sided dimension-exact Haar bounds in the operator metric on every compact subgroup of the orthogonal group. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Gauge
open Orbit Rotor Speed CompactTurn
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {K : Type*} [Fintype K]

abbrev dimension (G : Subgroup (Turn K)) := finrank ℝ (tangent G)

variable (G : Subgroup (Turn K)) [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem uniform (g : G) (r : ℝ) :
    μ.real (ball g r) = μ.real (ball 1 r) := by
  have e : (fun x : G => g * x) ⁻¹' ball g r = ball 1 r := by
    ext x
    have iso : dist (g*x) (g*1) = dist x 1 := Rotor.left g.val x.val 1
    rw [mul_one] at iso
    rw [mem_preimage,mem_ball,mem_ball,iso]
  exact congrArg ENNReal.toReal ((measure_preimage_mul μ g (ball g r)).symm.trans
    (congrArg μ e))

theorem estimate :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      (∀ r ∈ Ioc (0:ℝ) 1, c * r ^ dimension G ≤ μ.real (ball 1 r)) ∧
      ∀ r > (0:ℝ), μ.real (ball 1 r) ≤ C * r ^ dimension G := by
  obtain ⟨b,pb,a,pa,anti,full⟩ := chart G
  have pos : 0 < cost (tangent G) + 1 := add_pos_of_nonneg_of_pos (nonneg _) zero_lt_one
  have lip (u v : G) : dist (coord u) (coord v) ≤ (cost (tangent G) + 1) * dist u v :=
    (upper u v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  exact regular (A:=G) (E:=tangent G) (f:=coord) μ (uniform G μ) (continuous G) origin pos lip
    pb anti pa (full.trans (image_subset_range _ _))

theorem balls :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1,
      c * r ^ dimension G ≤ μ.real (ball 1 r) ∧ μ.real (ball 1 r) ≤ C * r ^ dimension G := by
  obtain ⟨c,pc,C,pC,lo,hi⟩ := estimate G μ
  exact ⟨c,pc,C,pC,fun r hr => ⟨lo r hr,hi r hr.1⟩⟩

end Gauge
end CutOverlaps.Dictionary.MetricCode
end
