import CutOverlaps.FactorPast

/-! Passing a bounded word-and-mask observation from
the posterior back to its original experiment. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Posterior

variable {X D : Type*} [MeasurableSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ]
    {W : X → D} {T : X → Finset ℤ} {p : X → Law D}

theorem test (posterior : Posterior μ W T p) (read : ∀ w, MeasurableSet {x | W x = w})
    (f : D → Finset ℤ → ℝ) (bound : ∀ w, ∃ B, ∀ A, ‖f w A‖ ≤ B) :
    Integrable (fun x => (p x).mean (fun w => f w (T x))) μ ∧
    Integrable (fun x => f (W x) (T x)) μ ∧
    (∫ x, (p x).mean (fun w => f w (T x)) ∂μ) = ∫ x, f (W x) (T x) ∂μ := by
  let A (w) (x) := f w (T x)
  let I (w) := ({x | W x = w}).indicator (fun _ => (1:ℝ))
  let B (w) (x) := f w (T x) * (p x).atom w
  have trial (w) := posterior.single w (read w) (f w) (bound w)
  have tagged : (fun x => (p x).mean (fun w => f w (T x))) =
      fun x => ∑ w, B w x := funext fun x => (p x).group _
  have observed : (fun x => f (W x) (T x)) = fun x => ∑ w, (A w * I w) x := by
    funext x
    simp only [Pi.mul_apply,A,I,Set.indicator,Set.mem_setOf_eq,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have tag_ok (w) (_ : w ∈ Finset.univ) : Integrable (B w) μ := (trial w).2.1
  have obs_ok (w) (_ : w ∈ Finset.univ) : Integrable (A w * I w) μ := (trial w).1
  rw [tagged,observed]
  refine ⟨integrable_finset_sum _ tag_ok,integrable_finset_sum _ obs_ok,?_⟩
  rw [integral_finset_sum _ tag_ok,integral_finset_sum _ obs_ok]
  exact Finset.sum_congr rfl fun w _ => (trial w).2.2

end CutOverlaps.Dictionary.Posterior
