import CutOverlaps.Shifted

/-!
# The full exterior controls the error at a reveal

Any intermediate history containing the local predictor can be used.
Its probability error in L¹ is bounded by the exterior prediction error.
-/

noncomputable section
open MeasureTheory
namespace CutOverlaps

variable {Ω : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ}

lemma expected_abs_cond (hm : m ≤ m₀) (hf : Integrable f μ) :
    (∫ x, |μ[f | m] x| ∂μ) ≤ ∫ x, |f x| ∂μ := by
  let u := fun x => |f x|
  have up : f ≤ᵐ[μ] u := Filter.Eventually.of_forall fun _ => le_abs_self _
  have lo : -f ≤ᵐ[μ] u := Filter.Eventually.of_forall fun _ => neg_le_abs _
  have le : (fun x => |μ[f | m] x|) ≤ᵐ[μ] μ[u | m] := by
    filter_upwards [condExp_mono (m := m) hf hf.abs up,
      condExp_mono (m := m) hf.neg hf.abs lo,condExp_neg (μ := μ) f m] with x a b eq
    rw [eq,Pi.neg_apply] at b
    exact abs_le.mpr ⟨neg_le.mp b,a⟩
  exact (integral_mono_ae integrable_condExp.abs integrable_condExp le).trans_eq
    (integral_condExp hm)

lemma exterior_error (hme : m ≤ e) (he : e ≤ m₀)
    (mg : Measurable[m] g) (ig : Integrable g μ) :
    (∫ x, |μ[f | m] x - g x| ∂μ) ≤ ∫ x, |μ[f | e] x - g x| ∂μ := by
  have eq : μ[μ[f | e] - g | m] =ᵐ[μ] μ[f | m] - g := by
    refine (condExp_sub integrable_condExp ig m).trans ?_
    rw [condExp_of_stronglyMeasurable (hme.trans he) mg.stronglyMeasurable ig]
    exact (condExp_condExp_of_le hme he).sub (Filter.EventuallyEq.refl _ _)
  apply le_trans _ (expected_abs_cond (hme.trans he)
    (integrable_condExp.sub ig) (f := μ[f | e] - g))
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [eq] with x hx
  exact congrArg abs hx.symm

end CutOverlaps
