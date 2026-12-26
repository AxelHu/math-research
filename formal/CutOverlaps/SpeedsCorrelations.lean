import CutOverlaps.RotationCovariance
import CutOverlaps.RotationSmoothing
import CutOverlaps.SpeedsBounds

/-! Each eigenspace pays for its own dimension with its contribution to the trace. One factor of the displacement is bounded by the diameter, the other by the speed of the eigenspace. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor CompactTurn

open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {g : Γ} {w : ℝ}

def Profile (g : Γ) (w : ℝ) :=
  ∀ j : ℕ, ∀ σ : Γ →* Turn (Fin j), Continuous σ → Rotor.step (σ g) ≤ j * w

theorem part_step (speed : Profile g w) (co : ∀ x, Continuous (fun a => π a x))
    {V : Submodule ℝ E} (inv : ∀ a : Γ, ∀ x ∈ V, π a x ∈ V)
    [FiniteDimensional ℝ V] (x : E) (hx : x ∈ V) :
    ‖π g x - x‖ ≤ finrank ℝ V * w * ‖x‖ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  let z : V := ⟨x,hx⟩
  have bound := speed _ (Covar.chart inv e) (Covar.chart_continuous co inv e)
  have le := (step_eval (Covar.chart inv e g) (e z)).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  change ‖e (Covar.part inv g (e.symm (e z))) - e z‖ ≤ _ at le
  rw [e.symm_apply_apply,←map_sub,e.norm_map,e.norm_map] at le
  exact le

theorem trace_budget {r v x y m : ℝ} (nn : 0 ≤ w) (p : 0 < r) (pv : 0 ≤ v)
    (diam : v ≤ 2 * x) (motion : v ≤ m * w * x) (trace : m * r ≤ y^2) :
    r * v^2 ≤ 2 * w * y^2 * x^2 := by
  have a := mul_le_mul diam motion pv (pv.trans diam)
  rw [sq]
  refine (mul_le_mul_of_nonneg_left a p.le).trans ?_
  calc
    _ = 2 * w * (m*r) * x^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left trace (by positivity))
      (sq_nonneg x)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The trace estimate removes the spectral cutoff and gives a dimension-free half-Hölder bound in Haar mean square. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor CompactTurn

open Module.End InnerProductSpace
variable {Γ E : Type*} [Group Γ] [MetricSpace Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {g : Γ} {w : ℝ}

variable [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] [MeasurableMul Γ]
    [CompleteSpace E] (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (co : ∀ x, Continuous (fun a => π a x))
include co

theorem block_cost (nn : 0 ≤ w) (speed : Profile g w) (y : E) (r : ℝ) (x : E)
    (hx : x ∈ eigenspace (Covar.operator μ (fun a => π a y)).toLinearMap r) :
    ⟪π g x - x,Covar.operator μ (fun a => π a y) (π g x - x)⟫ ≤
      2*w*‖y‖^2 * ‖x‖^2 := by
  let V := eigenspace (Covar.operator μ (fun a => π a y)).toLinearMap r
  have inv := Covar.invariant μ co y r
  have eq : Covar.operator μ (fun a => π a y) (π g x - x) = r • (π g x - x) :=
    mem_eigenspace_iff.mp (V.sub_mem (inv g x hx) hx)
  rw [eq,inner_smul_right,real_inner_self_eq_norm_sq]
  rcases le_or_gt r 0 with le|p
  · exact (mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg _)).trans (by positivity)
  letI : FiniteDimensional ℝ V := ContinuousLinearMap.finite_dimensional_eigenspace
    (Covar.compact μ (co y)) r p.ne'
  have all (a : Γ) : ‖π a y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [(π a).norm_map]
  have tr : (finrank ℝ V : ℝ) * r ≤ ‖y‖^2 := Covar.rank_bound μ (co y) all
  have diam := norm_sub_le (π g x) x
  rw [(π g).norm_map,←two_mul] at diam
  exact trace_budget nn p (norm_nonneg _) diam (part_step speed co inv x hx) tr

theorem energy (nn : 0 ≤ w) (speed : Profile g w) (x y : E) :
    (∫ a, (⟪π g x,π a y⟫ - ⟪x,π a y⟫)^2 ∂μ) ≤ 2*w*‖y‖^2 * ‖x‖^2 := by
  let T := (π g).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  simp only [←inner_sub_left]
  rw [←Covar.quadratic μ (co y)]
  refine Covar.spectral (Covar.compact μ (co y)) (Covar.symmetric μ (co y)) T ?_
    (block_cost μ co nn speed y) x
  intro r z hz
  exact Submodule.sub_mem _ (Covar.invariant μ co y r g z hz) hz

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The estimate on a logarithm neighborhood gives a common modulus for matrix coefficients of all strongly continuous orthogonal actions, including on infinite-dimensional spaces. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

theorem local_profile [CompactSpace G] (pf : brackets G = Gauge.tangent G)
    (a : Chart G r) {g : G} (small : dist g 1 < r) : Profile g (dist g 1) := by
  intro j σ co
  have b := small_step pf a co small
  rw [Fintype.card_fin] at b
  exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) dist_nonneg)

theorem global_profile [CompactSpace G] [PreconnectedSpace G]
    (pf : brackets G = Gauge.tangent G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : G, Profile g (C * dist g 1) := by
  obtain ⟨C,p,b⟩ := linear pf
  refine ⟨C,p,?_⟩
  intro g j σ co
  have e := b j σ co g 1
  rw [map_one,CompactTurn.dist_one] at e
  have nn := zero_le_one.trans p
  refine e.trans ?_
  rw [mul_left_comm,←mul_assoc]
  gcongr
  exact Nat.sub_le _ _

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {π : G →* (E ≃ₗᵢ[ℝ] E)}

theorem local_energy (pf : brackets G = Gauge.tangent G) (a : Chart G r)
    {g : G} (small : dist g 1 < r) (co : ∀ x, Continuous (fun h => π h x)) (x y : E) :
    (∫ h, (⟪π g x,π h y⟫ - ⟪x,π h y⟫)^2 ∂μ) ≤
      2 * dist g 1 * ‖y‖^2 * ‖x‖^2 :=
  energy μ co dist_nonneg (local_profile pf a small) x y

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! For probability densities the squared L² norm costs one power of the height. No spectral threshold is needed. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
  {r : ℝ}

open Regular Cone Sieve
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {B M θ η δ : ℝ}

theorem density_square {f : G → ℝ} (hf : Sieve.Test μ B r f) :
    ‖Regular.vec μ hf.prob.cont‖^2 ≤ B := by
  rw [←real_inner_self_eq_norm_sq,Regular.inner_vec]
  have ia := (hf.prob.cont.mul hf.prob.cont).integrable_of_hasCompactSupport (μ:=μ)
    (HasCompactSupport.of_compactSpace _)
  have ib := (continuous_const.mul hf.prob.cont : Continuous (fun x => B * f x)).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono ia ib (fun x => mul_le_mul_of_nonneg_right (hf.upper x) (hf.prob.nn x))).trans_eq ?_
  change ∫ x, B * f x ∂μ = B
  rw [integral_const_mul,hf.prob.mean,mul_one]

theorem correlation (pf : brackets G = Gauge.tangent G)
    (a : Chart G δ) (t : G) (small : dist t 1 < δ) (f g : G → ℝ)
    (cf : Continuous f) (cg : Continuous g) :
    (∫ z, Sieve.diff t (Regular.coeff μ f g) z ^ 2 ∂μ) ≤
      2 * dist t 1 * ‖Regular.vec μ cg‖^2 * ‖Regular.vec μ cf‖^2 := by
  have e : dist t⁻¹ 1 = dist t 1 := inv_one_dist _
  have h := local_energy μ pf a (e.trans_lt small) (Regular.strong μ)
    (Regular.vec μ cf) (Regular.vec μ cg)
  have eq (z) : Sieve.diff t (Regular.coeff μ f g) z ^ 2 =
      (Regular.coeff μ f g (t*z) - Regular.coeff μ f g z)^2 := by unfold Sieve.diff; ring
  simpa only [Regular.coeff_vec μ cf cg,Regular.coeff_simple μ cf cg,inv_inv,e,←eq] using h

theorem test_bound (pf : brackets G = Gauge.tangent G)
    (a : Chart G δ) (small : 2*r < δ) (t : G) (near : dist t 1 ≤ 2*r)
    (f g : G → ℝ) (hf : Sieve.Test μ B r f) (hg : Sieve.Test μ B r g) :
    (∫ z, Sieve.diff t (Regular.coeff μ f g) z ^ 2 ∂μ) ≤ 4*r*B^2 := by
  have u := density_square hf
  have v := density_square hg
  have p := dist_nonneg.trans near
  refine (correlation (μ:=μ) pf a t (near.trans_lt small) f g hf.prob.cont hg.prob.cont).trans ?_
  calc
    _ ≤ 2 * (2*r) * B * B :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left near (by norm_num)) v
        (sq_nonneg _) (by positivity)) u (sq_nonneg _)
          (mul_nonneg (by positivity) ((sq_nonneg _).trans v))
    _ = _ := by ring

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
