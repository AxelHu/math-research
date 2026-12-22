import EntropySecondOrder.PowerBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuously differentiable averages of polynomially bounded families
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open Polynomial

structure Regular (f : ℝ → ℝ → ℝ) : Prop where
  bounded : Growth f
  cont : ∀ t, Continuous (f t)
  rate : ∃ r : ℝ → ℝ → ℝ, Growth r ∧ (∀ t, Continuous (r t)) ∧
    (∀ x, Continuous (fun t => r t x)) ∧
    ∀ t x, HasDerivAt (fun u => f u x) (r t x) t

namespace Regular
variable {f g : ℝ → ℝ → ℝ}

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun t x => f t x + g t x) := by
  obtain ⟨p,hp,cp,tp,dp⟩ := hf.rate
  obtain ⟨q,hq,cq,tq,dq⟩ := hg.rate
  exact ⟨hf.bounded.add hg.bounded,fun t => (hf.cont t).add (hg.cont t),
    fun t x => p t x + q t x, hp.add hq,fun t => (cp t).add (cq t),
    fun x => (tp x).add (tq x),fun t x => (dp t x).add (dq t x)⟩

theorem scale (a : ℝ) (hf : Regular f) : Regular (fun t x => a * f t x) := by
  obtain ⟨p,hp,cp,tp,dp⟩ := hf.rate
  exact ⟨(Growth.const a).mul hf.bounded,fun t => continuous_const.mul (hf.cont t),
    fun t x => a * p t x, (Growth.const a).mul hp,
    fun t => continuous_const.mul (cp t), fun x => continuous_const.mul (tp x),
    fun t x => (dp t x).const_mul a⟩

theorem mem (hf : Regular f) (t : ℝ) : MemLp (f t) 2 std := by
  simpa only [one_mul,add_zero] using hf.bounded.affine t (hf.cont t) 1 0

/-- Differentiation in time against a fixed noise test in L². -/
theorem tested (hf : Regular f) {a : ℝ → ℝ} (ha : MemLp a 2 std) :
    ContDiff ℝ 1 (fun t => ∫ x, a x * f t x ∂std) := by
  obtain ⟨q,hq,cq,tq,dq⟩ := hf.rate
  let F := fun t x => a x * f t x
  let G := fun t x => a x * q t x
  have iq (t : ℝ) : AEStronglyMeasurable (G t) std :=
    ha.aestronglyMeasurable.mul (cq t).aestronglyMeasurable
  have iF (t : ℝ) : Integrable (F t) std := ha.integrable_mul (hf.mem t)
  have bound (t : ℝ) : ∃ w : ℝ → ℝ, Integrable w std ∧
      ∀ x, ∀ u ∈ Set.Iio (t+1), ‖G u x‖ ≤ w x := by
    obtain ⟨p,hp⟩ := hq (t+1)
    refine ⟨fun x => |a x| * p.eval (-x),ha.norm.integrable_mul (polynomial_mem p),?_⟩
    intro x u hu
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hp u (le_of_lt hu) x) (abs_nonneg _)
  have d (t : ℝ) : HasDerivAt (fun r => ∫ x, F r x ∂std) (∫ x, G t x ∂std) t := by
    obtain ⟨w,iw,hw⟩ := bound t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := w)
      (Iio_mem_nhds (lt_add_one t))
      (Eventually.of_forall fun r => (iF r).aestronglyMeasurable)
      (iF t) (iq t) (Eventually.of_forall hw) iw
      (Eventually.of_forall fun x u _ => (dq u x).const_mul (a x))).2
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (d t).differentiableAt,?_⟩
  change Continuous (deriv (fun r => ∫ x, F r x ∂std))
  rw [show deriv (fun r => ∫ x, F r x ∂std) =
      (fun t => ∫ x, G t x ∂std) from funext fun t => (d t).deriv]
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨w,iw,hw⟩ := bound t
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := std) (F := G) (f := G t) w (Eventually.of_forall iq) ?_ iw ?_
  · filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    exact Eventually.of_forall fun x => hw x s hs
  · exact Eventually.of_forall fun x => ((tq x).tendsto t).const_mul (a x)

end Regular
end EntropySecondOrder
