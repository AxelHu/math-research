import SliceOscillations.Scalars.Tests

/-! The distribution of the tail after conditioning on a prefix is the
original product distribution. The sum runs over addresses before projection. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Bernoulli

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Majorant Prefix Tests

theorem observation (v : Circle) : Measurable (obs v) :=
  ((continuous_project v).comp tiny.code_continuous).measurable

theorem projected (v : Circle) : sigma v = p.map (obs v) := by
  rw [sigma,tiny.projected_law]
  rfl

theorem support (v : Circle) : ∀ᵐ y ∂sigma v, y ∈ N v := by
  have c : IsCompact (N v) := tiny.compact.image (continuous_project _)
  rw [projected]
  refine (ae_map_iff (observation v).aemeasurable c.measurableSet).mpr ?_
  exact ae_of_all _ fun x => ⟨tiny.code x,⟨x,rfl⟩,rfl⟩

variable {f : ℝ → ℝ}

theorem one (a : Test f) (v : Circle) {k : ℕ} (w : Word k) :
    (∫ x in symbolic w, f (obs v x) ∂p) =
      probability k * ∫ t, f (branch v w t) ∂sigma (v * spin k) := by
  let q := ProbabilityTheory.cond p (symbolic w)
  have pos : p (symbolic w) ≠ 0 := by
    rw [Averages.Majorant.p,GaussianPins.mass]
    exact pow_ne_zero _ (by simp)
  have tail : q.map (GPProjectedCylinders.drop k) = p :=
    IndependentSuffix.iid_drop_conditioned (GaussianPins.symbol 169) k w pos
  have inside : ∀ᵐ x ∂q, x ∈ symbolic w := ProbabilityTheory.ae_cond_mem (symbolic_meas w)
  have eq : (∫ x, f (obs v x) ∂q) =
      ∫ t, f (branch v w t) ∂sigma (v * spin k) := by
    have m : Measurable (fun t => f (branch v w t)) :=
      a.measurable.comp (continuous_branch _ _).measurable
    have h : Measurable (fun x => f (branch v w (obs (v * spin k) x))) :=
      m.comp (observation _)
    rw [projected,integral_map (observation _).aemeasurable m.aestronglyMeasurable,
      ← tail,integral_map (GPProjectedCylinders.drop_meas k).aemeasurable
        h.aestronglyMeasurable]
    exact integral_congr_ae (inside.mono fun x hx => congrArg f (project_word _ _ x hx))
  unfold q ProbabilityTheory.cond at eq
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at eq
  have pr := ENNReal.toReal_pos pos (measure_ne_top p (symbolic w))
  have r : probability k = (p (symbolic w)).toReal := by
    rw [show (p (symbolic w)).toReal = p.real (symbolic w) from rfl,
      Averages.CentralRun.rate,probability,inv_pow]
  rw [← eq,r,mul_inv_cancel_left₀ pr.ne']

theorem partition {g : Stream → ℝ} (h : Integrable g p) (k : ℕ) :
    ∫ x, g x ∂p = ∑ w : Word k, ∫ x in symbolic w, g x ∂p := by
  have eq : g = fun x => ∑ w : Word k, (symbolic w).indicator g x := by
    funext x
    symm
    rw [Finset.sum_eq_single_of_mem (addr k x) (Finset.mem_univ _)]
    · exact Set.indicator_of_mem (show x ∈ symbolic (addr k x) from fun _ => rfl) _
    intro w _ ne
    exact Set.indicator_of_notMem (show x ∉ symbolic w from
      fun hw => ne (funext fun i => (hw i).symm)) _
  conv_lhs => rw [eq]
  rw [integral_finset_sum _ fun w _ => h.indicator (symbolic_meas w)]
  simp only [integral_indicator (symbolic_meas _)]

theorem preserves (a : Test f) (v : Circle) (k : ℕ) :
    ∫ t, avg v k f t ∂sigma (v * spin k) = ∫ y, f y ∂sigma v := by
  simp only [avg]
  rw [integral_const_mul,integral_finset_sum _ fun w _ =>
    Tests.comp a (continuous_branch _ _).measurable,projected v,
    integral_map (observation v).aemeasurable a.measurable.aestronglyMeasurable,
    partition (Tests.comp a (observation v)) k]
  simp only [one a,Finset.mul_sum]

end SliceOscillations.Scalars.Bernoulli
