import CutOverlaps.JunctionRescaling
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Differentiation of the realized-symbol fractions, with the
integrable majorant needed by the diagonal ergodic theorem. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

theorem fluctuation_m (R : ℝ) (n : ℕ) : Measurable (fluctuation p h b R n) := by
  let c : Report (Path A) (List A) := ⟨chunk n,fun w => chunk_m n (· = w)⟩
  exact (Conditional.select_m c fun w => (rows p b).localInfo_m (letter A)
    h.measurable (S.radius R w)).sub ((rows p h).surprise_m (letter A))

variable {p} (d : IntegrableWords p S) (z : Finer F G) {R : ℝ} (pos : 0 < R)
include d z pos

theorem error : ∀ᵐ x ∂p.μ, Tendsto (fun n => fluctuation p h b R n x) atTop (𝓝 0) := by
  let q (x : Path A) (i : A) (u : E) :=
    Slice.posterior p.μ (signal F) (past x,u) ((letter A).fibre i)
  have mq (x : Path A) (i : A) : Measurable (q x i) :=
    ((Slice.posterior p.μ (signal F)).measurable_coe ((letter A).fibre_m i)).comp
      (measurable_const.prodMk measurable_id)
  have v (x y : Path A) (e : signal G y = signal G x) (i : A) :
      (rows p h).row y ((letter A).fibre i) = q x i (F y) := by
    unfold q
    rw [←show past y = past x from (Prod.mk.inj e).1]
    rfl
  have refine (x y) (e : signal F x = signal F y) :
      signal G x = signal G y ∧ F x = F y := by
    simp only [signal,Prod.mk.injEq] at e ⊢
    exact ⟨⟨e.1,z _ _ e.2⟩,e.2⟩
  filter_upwards [(rows p b).error_limit (letter A) h.measurable (rows p h)
    (S.shrinking d pos) refine q mq v] with x hx
  have t : Tendsto (fun n => chunk n x) atTop (comap List.length atTop) := by
    rw [tendsto_comap_iff]
    simp only [Function.comp_def,length_chunk]
    exact tendsto_id
  exact hx.comp t

theorem negligible : ∀ᵐ x ∂p.μ,
    Tendsto (fun n => Average.triangle (shift 1) (fluctuation p h b R) n x) atTop (𝓝 0) := by
  let K := rows p b
  let L := rows p h
  let a := letter A
  obtain ⟨u,mu,iu,nu,bd⟩ := K.envelope a h.measurable (S.radius_pos pos)
    (S.radius_small pos) d.paid
  refine Average.diagonal p.erg (mu.add (L.surprise_m a)) (iu.add (L.cost a d.paid).1)
    (fun x => add_nonneg (nu x) (L.surprise_nn a x)) (fluctuation_m p h b R) ?_
    (error h b d z pos)
  filter_upwards [bd] with x hx
  intro n
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (K.localInfo_nn a _ _ _),abs_of_nonneg (L.surprise_nn a _)]
  exact add_le_add (hx (chunk n x)) le_rfl

end MetricFactor

end CutOverlaps.History.Junction
end

/-! Conditional mass at random depth, in bits per symbol. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

open Drift Average

theorem telescope {R : ℝ} (pos : 0 < R) (bd : ∀ x y, dist (F x) (F y) ≤ R) (n : ℕ) :
    ∀ᵐ x ∂p.μ, fee p b F R n x =
      total (shift 1) ((rows p b).surprise (letter A)) n x -
      total (shift 1) ((rows p h).surprise (letter A)) n x -
      ∑ i ∈ Finset.range n, fluctuation p h b R (n-i) ((shift 1)^[i] x) := by
  induction n with
  | zero => exact ae_of_all _ fun x => by simp [fee_zero p b bd,total]
  | succ n ih =>
    filter_upwards [formula p h b pos,p.erg.toMeasurePreserving.quasiMeasurePreserving.ae ih]
      with x hx e
    rw [hx,e,Drift.step,Drift.step,Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero]
    ring

variable {p} (d : IntegrableWords p S)
include d

theorem uncertainty_rate : ∀ᵐ x ∂p.μ, Tendsto
    (fun n => avg (shift 1) ((rows p h).surprise (letter A)) n x) atTop
    (𝓝 (uncertainty p h)) :=
  point p.erg ((rows p h).surprise_m (letter A)) ((rows p h).cost (letter A) d.paid).1
    ((rows p h).surprise_nn (letter A))

theorem fee_rate (z : Finer F G) {R : ℝ} (pos : 0 < R) (bd : ∀ x y, dist (F x) (F y) ≤ R) :
    ∀ᵐ x ∂p.μ, Tendsto (fun n => fee p b F R n x / n) atTop
      (𝓝 (uncertainty p b - uncertainty p h)) := by
  filter_upwards [uncertainty_rate b d,uncertainty_rate h d,negligible h b d z pos,
    ae_all_iff.mpr (telescope p h b pos bd)] with x lx rx dx ex
  have e := (lx.sub rx).sub dx
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with n
  rw [ex n,sub_div,sub_div]
  rfl

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem depth_rate {R : ℝ} (pos : 0 < R) :
    ∀ᵐ x ∂p.μ, Tendsto (fun n => bits (S.depth R n x) / n) atTop
      (𝓝 (Trip.chi p S.ρ / Real.log 2)) := by
  filter_upwards [point p.erg S.loss_m d.clock (fun x => (S.loss_pos x).le)] with x hx
  have l := (hx.sub ((tendsto_const_nhds (x := Real.log R)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))).div_const (Real.log 2)
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards with n
  rw [bits,S.log_depth pos,div_right_comm,avg]
  ring

end MetricFactor

end CutOverlaps.History.Junction
end

/-! The dyadic exponent of a point, conditioned on its past and
its coarser metric factor, evaluated at the original sample. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

def dimension := (uncertainty p (zero S) - uncertainty p h) * Real.log 2 / Trip.chi p S.ρ

theorem difference : dimension p h - dimension p b =
    (uncertainty p b - uncertainty p h) / (Trip.chi p S.ρ / Real.log 2) := by
  unfold dimension
  rw [div_div_eq_mul_div]
  ring

variable {p} (d : IntegrableWords p S) (z : Finer F G)
include d z

theorem sample : ∀ᵐ x ∂p.μ,
    Ball.Dyadic (((rows p b).row x).map F) (dimension p h - dimension p b) (F x) := by
  obtain ⟨R,pos,bd⟩ := h.bound
  filter_upwards [fee_rate h b d z pos bd,depth_rate d pos,live p h b pos]
    with x hx dx lx
  let ν := ((rows p b).row x).map F
  let r n := S.depth R n x
  have e (n : ℕ) : (rows p b).whole F x (r n) =
      ν (Metric.closedBall (F x) (r n)) := (rows p b).whole_eq h.measurable _ _
  have live' (n : ℕ) : 0 < ν.real (Metric.closedBall (F x) (r n)) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [←e]
    exact ((lx n).trans_le ((rows p b).contained (letter A) _ _ _)).ne'
  have t : Tendsto (fun n => chunk n x) atTop (comap List.length atTop) := by
    rw [tendsto_comap_iff]
    simp only [Function.comp_def,length_chunk]
    exact tendsto_id
  rw [difference]
  apply Density.interpolate (r := r) (fun n => S.radius_pos pos (chunk n x))
    (div_pos d.positive_chi log_two_pos) (tendsto_nhdsWithin_iff.mp
      ((S.shrinking d pos).comp t)).1 dx live'
  apply hx.congr'
  filter_upwards with n
  change bits ((rows p b).whole F x (r n)).toReal / _ = _
  rw [e]
  rfl

end MetricFactor

end CutOverlaps.History.Junction
end

/-! Two identities for conditioning. They are valid for arbitrary
measurable observations and require no positive-density hypothesis. -/

noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density
open Components Angles Cells Phase

open ProbabilityTheory
open scoped ProbabilityTheory
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Ω} {U : Ω → Z} {F : Ω → X}

theorem independent_left (ξ : Measure Y) [SFinite ξ] (ν : Measure Z) [SFinite ν]
    (κ : ProbabilityTheory.Kernel Z X) [IsMarkovKernel κ] :
    (ξ.prod (ν ⊗ₘ κ)).map MeasurableEquiv.prodAssoc.symm =
    ξ.prod ν ⊗ₘ κ.comap Prod.snd measurable_snd := by
  ext s hs
  have a := hs.preimage
    (MeasurableEquiv.prodAssoc (α := Y) (β := Z) (γ := X)).symm.measurable
  rw [Measure.map_apply (by fun_prop) hs,Measure.prod_apply a,Measure.compProd_apply hs,
    lintegral_prod _ (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := κ.comap Prod.snd measurable_snd) hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with y
  rw [Measure.compProd_apply (a.preimage (show Measurable (Prod.mk y : Z × X → _) from measurable_prodMk_left))]
  rfl

variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [Nonempty Ω]

theorem posterior_joint (m : Measurable U) (h : Measurable F) :
    μ.map U ⊗ₘ (Slice.posterior μ U).map F = μ.map (fun x => (U x,F x)) := by
  rw [Measure.compProd_map h,Slice.posterior,
    compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_map (measurable_id.prodMap h) (m.prodMk measurable_id)]
  rfl

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableEq Z]

theorem posterior_dimension {D : ℝ} (m : Measurable U) (h : Measurable F)
    (e : ∀ᵐ x ∂μ, Ball.Dyadic (((Conditional.given μ m).row x).map F) D (F x)) :
    ∀ᵐ z ∂μ.map U, Ball.Hausdorff (((Slice.posterior μ U).map F) z) D := by
  haveI : IsMarkovKernel ((Slice.posterior μ U).map F) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ h
  let κ := (Slice.posterior μ U).map F
  have j : ∀ᵐ v ∂μ.map U ⊗ₘ κ, Ball.Dyadic (κ v.1) D v.2 := by
    unfold κ
    rw [posterior_joint m h]
    apply (ae_map_iff (m.prodMk h).aemeasurable (joint_dyadic _ D)).mpr
    filter_upwards [e] with x hx
    rw [ProbabilityTheory.Kernel.map_apply _ h]
    exact hx
  filter_upwards [Measure.ae_ae_of_ae_compProd j] with z hz using complete _ hz

end Density

end CutOverlaps.History.Junction
end

/-! The reverse cut dominates the true joint law by the law with
an independent past. Transport the pointwise exponent on each
posterior, then forget the past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

variable (η : ProbabilityTheory.Kernel E E) [IsMarkovKernel η]
    (jointLaw : p.μ.map G ⊗ₘ η = p.μ.map (fun x => (G x,F x)))
include h b jointLaw

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem dominate :
    p.μ.map (fun x => (signal G x,F x)) ≪
    (p.μ.map past).prod (p.μ.map G) ⊗ₘ η.comap Prod.snd measurable_snd := by
  let P := fun x => (signal G x,F x)
  have m : Measurable P := (signal_m b.measurable).prodMk h.measurable
  have e : P ∘ splice 0 = MeasurableEquiv.prodAssoc.symm ∘
      (Prod.map past (fun x => (G x,F x)) : Path A × Path A → _) := by
    funext u
    have ea : past (splice 0 u) = past u.1 := by
      funext i
      change splice 0 u (-(i:ℤ)-1) = u.1 (-(i:ℤ)-1)
      simp [splice,show -(i:ℤ)-1 < 0 by omega]
    have eb : future (splice 0 u) = future u.2 := by
      funext i
      simp [splice]
    exact Prod.ext (Prod.ext ea (b.causal _ _ eb)) (h.causal _ _ eb)
  have a := p.ac.map m
  rw [joint,Measure.map_map m (measurable_splice _),e,←Measure.map_map
    (MeasurableEquiv.prodAssoc.symm.measurable)
    (past_m.prodMap (b.measurable.prodMk h.measurable)),
    ←Measure.map_prod_map p.μ p.μ past_m (b.measurable.prodMk h.measurable),
    ←jointLaw,Density.independent_left] at a
  exact a

omit jointLaw in
theorem forget (d : IntegrableWords p S) (z : Finer F G)
    (law : p.μ.map G ⊗ₘ η = p.μ.map (fun x => (G x,F x))) :
    ∀ᵐ u ∂p.μ.map G, Ball.Hausdorff (η u) (dimension p h - dimension p b) := by
  let κ := (Slice.posterior p.μ (signal G)).map F
  haveI : IsMarkovKernel κ := ProbabilityTheory.Kernel.IsMarkovKernel.map _ h.measurable
  let D := dimension p h - dimension p b
  have a := dominate p h b η law
  rw [←Density.posterior_joint (signal_m b.measurable) h.measurable] at a
  have hd := Density.posterior_dimension (signal_m b.measurable) h.measurable (sample h b d z)
  have c : ∀ᵐ v ∂p.μ.map (signal G) ⊗ₘ κ, Ball.Dyadic (η v.1.2) D v.2 := by
    apply (Measure.ae_compProd_iff (Density.joint_dyadic
      (η.comap (Prod.snd : Stream A × E → E) measurable_snd) D)).mpr
    filter_upwards [a.kernel_of_compProd,hd] with u hu eu using
      Density.dyadic_transfer hu eu.pointwise
  unfold κ at c
  rw [Density.posterior_joint (signal_m b.measurable) h.measurable] at c
  have e : ∀ᵐ v ∂p.μ.map G ⊗ₘ η, Ball.Dyadic (η v.1) D v.2 := by
    rw [law]
    apply (ae_map_iff (b.measurable.prodMk h.measurable).aemeasurable
      (Density.joint_dyadic η D)).mpr
    exact ae_of_ae_map ((signal_m b.measurable).prodMk h.measurable).aemeasurable c
  filter_upwards [Measure.ae_ae_of_ae_compProd e] with u hu using Density.complete _ hu

end MetricFactor

end CutOverlaps.History.Junction
end

/-! Exact dimensions of all metric factors, and exact dimensions
of the genuine regular conditional distributions over any measurable
factor between two of them. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

variable {p} (d : IntegrableWords p S)
include d

theorem exact : Ball.Hausdorff (p.μ.map F) (dimension p h) := by
  haveI : IsProbabilityMeasure (p.μ.map F) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  let η := ProbabilityTheory.Kernel.const E (p.μ.map F)
  let G := fun _ : Path A => (0:E)
  have e : p.μ.map G ⊗ₘ η = p.μ.map (fun x => (G x,F x)) := by
    unfold η G
    rw [Measure.compProd_const,Measure.map_const,measure_univ,one_smul,Measure.dirac_prod,
      Measure.map_map measurable_prodMk_left h.measurable]
    rfl
  haveI : IsProbabilityMeasure (p.μ.map G) :=
    Measure.isProbabilityMeasure_map measurable_const.aemeasurable
  obtain ⟨_,u⟩ := (forget p h (zero S) η d (fun _ _ _ => rfl) e).exists
  rw [show dimension p (zero S) = 0 by simp [dimension],sub_zero] at u
  exact u

theorem fibres {π : E → E} (m : Measurable π) (f : ∀ x, π (F x) = G x) :
    ∀ᵐ u ∂(p.μ.map F).map π, Ball.Hausdorff (condDistrib id π (p.μ.map F) u)
      (dimension p h - dimension p b) := by
  have e : (p.μ.map F).map π = p.μ.map G := by
    rw [Measure.map_map m h.measurable,show π ∘ F = G from funext f]
  rw [e]
  apply forget p h b _ d (fun x y hx => by rw [←f x,←f y,hx])
  rw [←e,compProd_map_condDistrib measurable_id.aemeasurable,
    Measure.map_map (m.prodMk measurable_id) h.measurable]
  apply congrArg (Measure.map · p.μ)
  funext x
  exact Prod.ext (f x) rfl

end MetricFactor

end CutOverlaps.History.Junction
end

/-! An ambient orthogonal realization of the quotient. Prove the
contraction rule by the two distance inequalities, with no arbitrary
choice of coordinates on the quotient. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

def proj (V : Submodule ℝ E) : E →L[ℝ] E := Vᗮ.starProjection

variable {V : Submodule ℝ E}

theorem projection_kill {x : E} : proj V x = 0 ↔ x ∈ V := by
  rw [proj,Submodule.starProjection_orthogonal_val,sub_eq_zero,eq_comm,
    Submodule.starProjection_eq_self_iff]

theorem projection_eq {x y : E} : proj V x = proj V y ↔ x - y ∈ V := by
  rw [←sub_eq_zero,←map_sub,projection_kill]

theorem projection_bound (V : Submodule ℝ E) (x : E) : ‖proj V x‖ ≤ ‖x‖ :=
  Vᗮ.norm_starProjection_apply_le x

theorem projection_le (x : E) {v : E} (hv : v ∈ V) :
    ‖proj V x‖ ≤ ‖x-v‖ := by
  have e := projection_bound V (x-v)
  rwa [map_sub,projection_kill.mpr hv,sub_zero] at e

theorem projected_length {f : E ≃ᵃ[ℝ] E} (inv : direction f V = V) {r : ℝ} (pos : 0 < r)
    (sim : ∀ x, ‖f.linear x‖ = r * ‖x‖) (x : E) :
    ‖proj V (f.linear x)‖ = r * ‖proj V x‖ := by
  change V.map f.linear.toLinearMap = V at inv
  apply le_antisymm
  · have t : f.linear (V.starProjection x) ∈ V :=
      (show V.map f.linear.toLinearMap ≤ V from inv.le)
        (Submodule.mem_map.mpr ⟨_,V.starProjection_apply_mem x,rfl⟩)
    apply (projection_le _ t).trans
    rw [←map_sub,sim,proj,Submodule.starProjection_orthogonal_val]
  have t := V.starProjection_apply_mem (f.linear x)
  obtain ⟨v,hv,e⟩ := Submodule.mem_map.mp
    ((show V ≤ V.map f.linear.toLinearMap from inv.ge) t)
  change f.linear v = _ at e
  conv_rhs => rw [proj,Submodule.starProjection_orthogonal_val,←e,←map_sub,sim]
  exact mul_le_mul_of_nonneg_left (projection_le _ hv) pos.le

variable [MeasurableSpace E] {S : Similarities A E}

theorem projected_step (a : A) (inv : direction (S.f a) V = V) (x y : E) :
    dist (proj V (S.f a x)) (proj V (S.f a y)) =
      S.ρ a * dist (proj V x) (proj V y) := by
  have q (x y : E) : (S.f a).linear (x-y) = S.f a x - S.f a y :=
    (S.f a).toAffineMap.linearMap_vsub _ _
  have sim (x : E) : ‖(S.f a).linear x‖ = S.ρ a * ‖x‖ := by
    have z := q x 0
    rw [sub_zero] at z
    rw [z,←dist_eq_norm,S.similarity,dist_zero_right]
  rw [dist_eq_norm,dist_eq_norm,←map_sub (proj V),←map_sub (proj V),←q]
  exact projected_length inv (S.pos a) sim _

end Similarities

end CutOverlaps.History.Junction
end

/-! Orthogonal projections and their entropy dimensions. As in the
paper the argument of a projection denotes its kernel. All quantities
at this interface use natural logarithms. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

def project (S : Similarities A E) (V : Submodule ℝ E) (x : Path A) := proj V (S.Y x)

theorem project_m (S : Similarities A E) (V : Submodule ℝ E) : Measurable (S.project V) :=
  (proj V).continuous.measurable.comp S.measurable

theorem projected (bd : S.bounded) (inv : ∀ a, direction (S.f a) V = V) :
    MetricFactor S (S.project V) := by
  obtain ⟨R,pos,h⟩ := bd
  have lim (x : Path A) := (projection_bound V _).trans (h x)
  refine ⟨S.project_m V,fun x y e => congrArg (proj V) (S.causal x y e),
    ⟨R+R,add_pos pos pos,fun x y =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (lim x) (lim y))⟩,?_⟩
  intro x y e
  unfold project
  rw [S.code x,S.code y,←e,S.projected_step (x 0) (inv _)]

omit [BorelSpace E] in
theorem project_between (S : Similarities A E) (le : V ≤ W) (x : Path A) :
    proj W (S.project V x) = S.project W x := by
  apply projection_eq.mpr
  apply le
  rw [project,proj,Submodule.starProjection_orthogonal_val,sub_right_comm,sub_self,zero_sub]
  exact V.neg_mem (V.starProjection_apply_mem _)

omit [BorelSpace E] in
theorem project_bot (S : Similarities A E) : S.project ⊥ = S.Y := by
  funext x
  simp [project,proj,Submodule.starProjection_top]

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def hn (S : Similarities A E) (p : Law A) :=
  MetricFactor.uncertainty p (MetricFactor.zero S) * Real.log 2

def hV (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) :=
  (Conditional.given p.μ (signal_m (S.project_m V))).entropy (letter A) * Real.log 2

def D (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) :=
  (S.hn p - S.hV p V) / Trip.chi p S.ρ

theorem D_eq (p : Law A) (h : MetricFactor S (S.project V)) :
    S.D p V = MetricFactor.dimension p h := by
  rw [D,hn,hV,MetricFactor.dimension,sub_mul]
  rfl

theorem D_bot (p : Law A) (bd : S.bounded) :
    S.D p ⊥ = MetricFactor.dimension p (MetricFactor.full bd) := by
  have h := MetricFactor.full bd
  rw [D,hn,hV,MetricFactor.dimension,sub_mul]
  have e : ∀ F : Path A → E, ∀ m : Measurable F, F = S.Y →
      (Conditional.given p.μ (signal_m m)).entropy (letter A) =
        MetricFactor.uncertainty p h := by
    rintro _ _ rfl
    rfl
  rw [e _ (S.project_m ⊥) S.project_bot]

end Similarities

end CutOverlaps.History.Junction
end

/-! Dimension conservation for nested invariant subspaces, including
the genuine posterior over any projected point. -/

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

theorem exact : Ball.Hausdorff (S.measure p) (S.D p ⊥) := by
  rw [S.D_bot p d.bounded]
  exact MetricFactor.exact (MetricFactor.full d.bounded) d

theorem projected (v : S.stable p V) :
    Ball.Hausdorff ((S.measure p).map (proj V)) (S.D p V) := by
  have h := Similarities.projected d.bounded v.2
  rw [D_eq p h,Similarities.measure,Measure.map_map (proj V).continuous.measurable S.measurable]
  exact MetricFactor.exact h d

theorem fibres (v : S.stable p V) : ∀ᵐ u ∂(S.measure p).map (proj V),
    Ball.Hausdorff (condDistrib id (proj V) (S.measure p) u) (S.D p ⊥ - S.D p V) := by
  have h := Similarities.projected d.bounded v.2
  rw [D_eq p h,S.D_bot p d.bounded]
  exact MetricFactor.fibres (MetricFactor.full d.bounded) h d (proj V).continuous.measurable
    (fun _ => rfl)

theorem nested (v : S.stable p V) (w : S.stable p W) (le : V ≤ W) :
    ∀ᵐ u ∂((S.measure p).map (proj V)).map (proj W),
    Ball.Hausdorff (condDistrib id (proj W) ((S.measure p).map (proj V)) u)
      (S.D p V - S.D p W) := by
  have h := Similarities.projected d.bounded v.2
  have b := Similarities.projected d.bounded w.2
  have e : (S.measure p).map (proj V) = p.μ.map (S.project V) :=
    Measure.map_map (proj V).continuous.measurable S.measurable
  rw [D_eq p h,D_eq p b]
  let P (μ : Measure E) [IsFiniteMeasure μ] := ∀ᵐ u ∂μ.map (proj W),
    Ball.Hausdorff (condDistrib id (proj W) μ u)
      (MetricFactor.dimension p h - MetricFactor.dimension p b)
  have move {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (z : μ = ν) :
      P ν → P μ := by subst ν; exact id
  exact move e (MetricFactor.fibres h b d (proj W).continuous.measurable (S.project_between le))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! A posterior lives on a translate of the kernel. Its exact
dimension cannot exceed the rank of that kernel. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

omit [BorelSpace E] [MeasurableSpace E] in
theorem rank_inside (le : V ≤ W) : dimension (W ⊓ Vᗮ) ≤ dimension W - dimension V := by
  have q : Disjoint V (W ⊓ Vᗮ) := V.orthogonal_disjoint.mono_right inf_le_right
  have e := Submodule.finrank_sup_add_finrank_inf_eq V (W ⊓ Vᗮ)
  rw [q.eq_bot,finrank_bot,add_zero] at e
  have z := (le_of_eq e.symm).trans (Submodule.finrank_mono (sup_le le inf_le_left))
  unfold dimension
  rw [le_sub_iff_add_le',←Nat.cast_add]
  exact Nat.cast_le.mpr z

omit [BorelSpace E] in
theorem exact_nonnegative {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ}
    (h : Ball.Hausdorff μ c) : 0 ≤ c := by
  obtain ⟨x,hx,sx⟩ := (h.pointwise.and Measure.support_mem_ae).exists
  have t := Density.dyadic_of_exponent sx hx
  exact ge_of_tendsto t.2 (Eventually.of_forall fun n =>
    div_nonneg (div_nonneg (neg_nonneg.mpr
      (Real.log_nonpos (t.1 n).le measureReal_le_one)) log_two_pos.le) (Nat.cast_nonneg _))

omit [BorelSpace E] in
theorem affine_rank {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ}
    (h : Ball.Hausdorff μ c) (z : E) (s : ∀ᵐ x ∂μ, x - z ∈ V) :
    c ≤ dimension V := by
  let f : V → E := fun v => v.val + z
  have iso : Isometry f := by
    refine isometry_iff_dist_eq.mpr fun x y => ?_
    exact dist_add_right _ _ _
  have cover : ∀ᵐ x ∂μ, x ∈ range f :=
    s.mono fun x hx => ⟨⟨x-z,hx⟩,sub_add_cancel _ _⟩
  have l := (h.positive _ (Ball.full_nonzero _ (ae_iff.mp cover))).trans
    iso.lipschitz.dimH_range_le
  have l' := l.trans_eq (Real.dimH_univ_eq_finrank V)
  have d := ENNReal.toReal_mono (by simp) l'
  simpa only [dimension,ENNReal.toReal_ofReal (exact_nonnegative h),ENNReal.toReal_natCast]
    using d

theorem slice_rank {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ}
    (le : V ≤ W) (inside : ∀ᵐ x ∂μ, x ∈ Vᗮ)
    (h : ∀ᵐ u ∂μ.map (proj W), Ball.Hausdorff (condDistrib id (proj W) μ u) c) :
    0 ≤ c ∧ c ≤ dimension W - dimension V := by
  have m := (proj W).continuous.measurable
  haveI : IsProbabilityMeasure (μ.map (proj W)) := Measure.isProbabilityMeasure_map m.aemeasurable
  obtain ⟨u,hu,su,iu⟩ := (h.and ((Slice.realized m).and
    (Slice.conditional_ae m inside))).exists
  obtain ⟨z,sz,iz⟩ := (su.and iu).exists
  refine ⟨exact_nonnegative hu,le_trans (affine_rank hu z ?_) (rank_inside le)⟩
  filter_upwards [su,iu] with x sx ix
  exact ⟨projection_eq.mp (sx.trans sz.symm),Vᗮ.sub_mem ix iz⟩

end Similarities

end CutOverlaps.History.Junction
end

/-! The dimension part of the upper bounds, on every invariant
quotient. -/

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

theorem rank (v : S.stable p V) (w : S.stable p W) (le : V ≤ W) :
    0 ≤ S.D p V - S.D p W ∧
    S.D p V - S.D p W ≤ dimension W - dimension V := by
  have m := (proj V).continuous.measurable
  haveI : IsProbabilityMeasure ((S.measure p).map (proj V)) :=
    Measure.isProbabilityMeasure_map m.aemeasurable
  apply slice_rank le _ (d.nested v w le)
  have e : ∀ᵐ x ∂S.measure p, proj V x ∈ Vᗮ :=
    ae_of_all _ fun x => Vᗮ.starProjection_apply_mem x
  exact (ae_map_iff m.aemeasurable Vᗮ.closed_of_finiteDimensional.measurableSet).mpr e

theorem upper (v : S.stable p V) : S.D p ⊥ ≤ dimension V + S.D p V := by
  have z : S.stable p ⊥ := ⟨bot_le,fun a => by
    change (⊥ : Submodule ℝ E).map (S.f a).linear.toLinearMap = _
    rw [Submodule.map_bot]⟩
  have e := (d.rank z v bot_le).2
  rw [show dimension (⊥ : Submodule ℝ E) = 0 by simp [dimension],sub_zero] at e
  exact sub_le_iff_le_add.mp e

theorem nonnegative (v : S.stable p V) : 0 ≤ S.D p V := by
  haveI : IsProbabilityMeasure ((S.measure p).map (proj V)) :=
    Measure.isProbabilityMeasure_map (proj V).continuous.measurable.aemeasurable
  exact exact_nonnegative (d.projected v)

end IntegrableWords

end CutOverlaps.History.Junction
end
