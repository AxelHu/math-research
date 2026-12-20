import SpectralThresholds.Orbit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Conditional expectations along noninvertible, measure-preserving dynamics. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

lemma invariant_measurable {f : α → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : AEStronglyMeasurable f μ) (h : f ∘ T =ᵐ[μ] f) :
    AEStronglyMeasurable[invariants T] f μ := by
  let g := hf.mk f
  let F (x : α) := limsup (fun n : ℕ => g (T^[n] x)) atTop
  have hm : Measurable F :=
    Measurable.limsup fun n => hf.stronglyMeasurable_mk.measurable.comp
      (hT.iterate n).measurable
  have he : F ∘ T = F := by
    funext x
    exact limsup_nat_add (fun n => g (T^[n] x)) 1
  have hi : Measurable[invariants T] F :=
    measurable_invariants_dom.mpr ⟨hm, fun s _ => by rw [he]⟩
  have hiter (n : ℕ) : f ∘ T^[n] =ᵐ[μ] f := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih => exact (hT.quasiMeasurePreserving.ae_eq ih).trans h
  have hg (n : ℕ) : g ∘ T^[n] =ᵐ[μ] f :=
    ((hT.iterate n).quasiMeasurePreserving.ae_eq hf.ae_eq_mk.symm).trans (hiter n)
  refine hi.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr hg] with x hx
  have e : (fun n => g (T^[n] x)) = fun _ : ℕ => f x := funext hx
  exact (congrArg (fun a : ℕ → ℝ => limsup a atTop) e).trans (limsup_const _)

variable [IsFiniteMeasure μ]

theorem mean_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : α → E} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (n : ℕ) :
    μ[f ∘ T^[n] | invariants T] =ᵐ[μ] μ[f | invariants T] := by
  symm
  have hm := invariants_le T
  have hn := hT.iterate n
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
    ((hn.integrable_comp hf.aestronglyMeasurable).mpr hf)
  · exact fun _ _ _ => integrable_condExp.integrableOn
  · intro s hs _
    have hinv := le_invariants_iterate T n s hs
    have hres := hn.restrict_preimage hs.1
    rw [hinv.2] at hres
    rw [setIntegral_condExp hm hf hs]
    have he := integral_map hres.measurable.aemeasurable
      (f := f) (μ := μ.restrict s)
    rw [hres.map_eq] at he
    exact he hf.integrableOn.aestronglyMeasurable
  · exact stronglyMeasurable_condExp.aestronglyMeasurable

lemma mean_eigen_zero {f : α → ℂ} {c : ℂ} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (hc : c ≠ 1) (he : f ∘ T =ᵐ[μ] c • f) :
    μ[f | invariants T] =ᵐ[μ] 0 := by
  have h : μ[f | invariants T] =ᵐ[μ] c • μ[f | invariants T] :=
    (mean_shift hT hf 1).symm.trans
      ((condExp_congr_ae he).trans (condExp_smul c f _))
  filter_upwards [h] with x hx
  change μ[f | invariants T] x = c * μ[f | invariants T] x at hx
  exact (mul_eq_zero.mp (show (c-1)*μ[f | invariants T] x = 0 by
    rw [sub_mul, one_mul, ← hx, sub_self])).resolve_left (sub_ne_zero.mpr hc)

lemma conditional_zero {f : α → ℝ} (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f) :
    ∀ᵐ x ∂μ, μ[f | invariants T] x = 0 → f x = 0 := by
  let s : Set α := {x | μ[f | invariants T] x = 0}
  have hs : MeasurableSet[invariants T] s :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton (0 : ℝ))
  have hm := invariants_le T
  have hz : ∫ x in s, f x ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf hs]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hx
  have hfa := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae h0) hf.integrableOn).mp hz
  exact (ae_restrict_iff' hs.1).mp hfa

omit [IsFiniteMeasure μ] in
lemma sq_integrable {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖^2) μ := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using hf

end SpectralThresholds
