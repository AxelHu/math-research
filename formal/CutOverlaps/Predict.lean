import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A one-step change of measure

At a given history, an upper bound for a conditional probability costs
a nonnegative amount F. Multiplying by exp (-F) makes the estimate
usable at the next step without normalizing the retained part.
-/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]

lemma exp_weight_integrable {F : Ω → ℝ} (hm : Measurable F) (h0 : ∀ x, 0 ≤ F x) :
    Integrable (fun x => Real.exp (-(F x))) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' hm.neg.exp.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (h0 x)

lemma step_integral (h : m ≤ m₀) {D B : Set Ω}
    (hD : MeasurableSet[m] D) (hB : MeasurableSet[m₀] B)
    {S F : Ω → ℝ} (ms : Measurable[m] S) (mf : Measurable[m] F)
    (ns : ∀ x, 0 ≤ S x) (nf : ∀ x, 0 ≤ F x) {q : ℝ}
    (hp : ∀ᵐ x ∂μ, x ∈ D →
      μ[B.indicator (fun _ => (1:ℝ)) | m] x ≤ Real.exp (F x) * q) :
    (∫ x in D ∩ B, Real.exp (-(S x + F x)) ∂μ) ≤
      q * ∫ x in D, Real.exp (-S x) ∂μ := by
  let a : Ω → ℝ := D.indicator (fun x => Real.exp (-(S x + F x)))
  let b : Ω → ℝ := B.indicator (fun _ => 1)
  have ma : StronglyMeasurable[m] a := ((ms.add mf).neg.exp.indicator hD).stronglyMeasurable
  have mb : Integrable b μ := (integrable_const _).indicator hB
  have aa : MeasurableSet[m₀] D := h _ hD
  have eq : a * b = (D ∩ B).indicator (fun x => Real.exp (-(S x + F x))) := by
    ext x
    by_cases hd : x ∈ D <;> by_cases hb : x ∈ B <;> simp [a,b,hd,hb]
  have hab : Integrable (a*b) μ := by
    rw [eq]
    exact (exp_weight_integrable ((ms.add mf).mono h le_rfl)
      (fun x => add_nonneg (ns x) (nf x))).indicator (aa.inter hB)
  have pull : μ[a*b | m] =ᵐ[μ] a * μ[b | m] :=
    condExp_mul_of_stronglyMeasurable_left ma hab mb
  rw [← integral_indicator (aa.inter hB), ← eq, ← integral_condExp h,
      ← integral_indicator aa, ← integral_const_mul]
  have ht := (exp_weight_integrable (μ := μ) (ms.mono h le_rfl) ns).indicator aa
  refine integral_mono_ae integrable_condExp (ht.const_mul q) ?_
  filter_upwards [pull,hp] with x e gx
  rw [e, Pi.mul_apply]
  by_cases hd : x ∈ D
  · simp only [a,indicator_of_mem hd]
    calc
      _ ≤ Real.exp (-(S x + F x)) * (Real.exp (F x) * q) :=
        mul_le_mul_of_nonneg_left (gx hd) (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, show -(S x + F x) + F x = -S x by ring, mul_comm]
  · simp [a,hd]

end CutOverlaps
