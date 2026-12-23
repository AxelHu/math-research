import CutOverlaps.Prediction

/-! Conditional subprobability coding on report cells. The reference
event can be null, and the pointwise price can vary within a cell. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}

theorem invoice (mb : MeasurableSet B) {f : Ω → ℝ} (hf : Integrable f μ)
    (predict : ∀ U ∈ P.parts, ∃ q : Set Ω → ℝ,
      (∀ V ∈ Y.parts, 0 ≤ q V) ∧ (∑ V ∈ Y.parts, q V) ≤ 1 ∧
      ∀ V ∈ Y.parts, ∀ x ∈ (B ∩ U) ∩ V, 0 < q V ∧ bits (q V) ≤ f x) :
    entropy μ B Y P ≤ ∫ x in B, f x ∂μ := by
  rw [entropy,P.integral_sum μ mb (score_integrable μ B Y P),P.integral_sum μ mb hf]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨q,nn,one,valid⟩ := predict U hU
  have m := mb.inter (P.part_meas hU)
  rw [own_row μ Y P mb hU,Y.integral_sum μ m hf]
  have supported (V : Set Ω) (hV : V ∈ Y.parts) (p : 0 < μ.real ((B ∩ U) ∩ V)) :
      0 < q V := by
    rcases ((B ∩ U) ∩ V).eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,measureReal_empty] at p
      exact (lt_irrefl _ p).elim
    exact (valid V hV x hx).1
  refine (gibbs_row Y.parts (fun _ _ => measureReal_nonneg)
    (Y.mass_sum μ m) nn one supported).trans ?_
  refine Finset.sum_le_sum fun V hV => ?_
  have le : (∫ _ in (B ∩ U) ∩ V, bits (q V) ∂μ) ≤ ∫ x in (B ∩ U) ∩ V, f x ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn (m.inter (Y.part_meas hV))
      (fun x hx => (valid V hV x hx).2)
  rwa [setIntegral_const,smul_eq_mul] at le

end CutOverlaps.History.Route
