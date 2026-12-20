import DependentRotations.WeakTrace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral

/-!
# Centered translates of continuous tests on a compact group

The integral of the orbit is first computed in C(G, ℝ). Evaluation is
continuous there, so we never need point evaluation on L².
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

/-- A continuous integrand on a compact probability space. -/
theorem compact_integrable {E : Type*} [NormedAddCommGroup E] {f : G → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

def intoL2 (μ : Measure G) [IsProbabilityMeasure μ] := ContinuousMap.toLp (E := ℝ) 2 μ ℝ

theorem intoL2_bound (f : C(G,ℝ)) : ‖intoL2 μ f‖ ≤ ‖f‖ := by
  have h : ⇑(intoL2 μ f) =ᵐ[μ] ⇑f := ContinuousMap.coeFn_toLp μ f
  obtain ⟨hi,he⟩ := lp_square_rep h
  have hs : ‖intoL2 μ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← he]
    have hu := integral_mono hi (integrable_const (‖f‖ ^ 2)) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2)
    simpa using hu
  nlinarith [norm_nonneg f]

def centeredTest (μ : Measure G) (f : C(G,ℝ)) : C(G,ℝ) :=
  f - ContinuousMap.const G (∫ g, f g ∂μ)

omit [BorelSpace G] in
theorem centeredTest_bound {f : C(G,ℝ)} (hf : ∀ g, ‖f g‖ ≤ 1) :
    ‖centeredTest μ f‖ ≤ 2 := by
  have hm : ‖∫ g, f g ∂μ‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := μ) (f := ⇑f) (Filter.Eventually.of_forall hf)
  refine ((centeredTest μ f).norm_le (by norm_num : (0:ℝ) ≤ 2)).2 fun g => ?_
  exact (norm_sub_le (f g) (∫ y, f y ∂μ)).trans (by linarith [hf g])

variable [Group G] [ContinuousMul G]

def translated (μ : Measure G) (f : C(G,ℝ)) : C(G,C(G,ℝ)) :=
  ContinuousMap.curry
    (show C(G × G, ℝ) from ⟨fun p => centeredTest μ f (p.2 * p.1),
      (centeredTest μ f).continuous.comp (continuous_snd.mul continuous_fst)⟩)

omit [BorelSpace G] [IsProbabilityMeasure μ] in
theorem translated_bound {d : G → G → ℝ} {L : ℝ}
    (hi : ∀ x g h, d (x*g) (x*h) = d g h) {f : C(G,ℝ)}
    (hf : ∀ g h, ‖f g - f h‖ ≤ d g h * L) (g h : G) :
    ‖translated μ f g - translated μ f h‖ ≤ d g h * L := by
  have hn := (norm_nonneg _).trans (hf g h)
  apply (ContinuousMap.norm_le _ hn).2
  intro x
  change ‖(f (x*g) - ∫ y, f y ∂μ) - (f (x*h) - ∫ y, f y ∂μ)‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  simpa only [hi] using hf (x*g) (x*h)

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

theorem translated_zero (f : C(G,ℝ)) : ∫ g, translated μ f g ∂μ = 0 := by
  have hi : Integrable (translated μ f) μ := compact_integrable (translated μ f).continuous
  ext h
  change ContinuousMap.evalCLM ℝ h (∫ g, translated μ f g ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  change ∫ g, centeredTest μ f (h*g) ∂μ = 0
  rw [integral_mul_left_eq_self]
  change ∫ g, (f g - ∫ y, f y ∂μ) ∂μ = 0
  rw [integral_sub (compact_integrable f.continuous) (integrable_const _)]
  simp

end DependentRotations.Mixing
