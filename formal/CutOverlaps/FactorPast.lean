import CutOverlaps.FactorLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The posterior is the actual conditional word law for
a sub-sigma-algebra reading the translated mask. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary

def Posterior {X D : Type*} [m₀ : MeasurableSpace X] (μ : Measure X)
    (W : X → D) (T : X → Finset ℤ) (p : X → Law D) :=
  ∃ m : MeasurableSpace X, m ≤ m₀ ∧ (∀ A, MeasurableSet[m] {x | T x = A}) ∧
    ∀ w, (fun x => (p x).atom w) =ᵐ[μ]
      μ[({x | W x = w}).indicator (fun _ => (1:ℝ)) | m]

namespace Posterior
variable {X D : Type*} [m₀ : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {W : X → D} {T : X → Finset ℤ} {p : X → Law D}

omit m₀ in
theorem measurable {m : MeasurableSpace X} (h : ∀ A, MeasurableSet[m] {x | T x = A})
    (f : Finset ℤ → ℝ) : Measurable[m] (fun x => f (T x)) := by
  intro U _
  have eq : (fun x => f (T x)) ⁻¹' U =
      ⋃ A : Finset ℤ, if f A ∈ U then {x | T x = A} else ∅ := by
    ext x
    rw [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · exact fun hx => ⟨T x,by rw [if_pos hx]; exact rfl⟩
    rintro ⟨A,ha⟩
    split at ha
    next hy => exact (show T x = A from ha).symm ▸ hy
    exact ha.elim
  rw [eq]
  exact MeasurableSet.iUnion fun A => by split <;> [exact h _;exact MeasurableSet.empty]

theorem single (posterior : Posterior μ W T p) (w : D) (read : MeasurableSet {x | W x = w})
    (f : Finset ℤ → ℝ) (bound : ∃ B, ∀ A, ‖f A‖ ≤ B) :
    let A := fun x => f (T x)
    let I := ({x | W x = w}).indicator (fun _ => (1:ℝ))
    let B := fun x => f (T x) * (p x).atom w
    Integrable (A*I) μ ∧ Integrable B μ ∧ (∫ x, B x ∂μ) = ∫ x, (A*I) x ∂μ := by
  obtain ⟨m,sub,hm,h⟩ := posterior
  obtain ⟨K,high⟩ := bound
  intro A I B
  have ma : Measurable[m] A := measurable hm f
  have ia : Integrable A μ := Integrable.of_bound
    (ma.mono sub le_rfl).aestronglyMeasurable K (.of_forall fun _ => high _)
  have ii : Integrable I μ := (integrable_const _).indicator read
  have prod : Integrable (A*I) μ := by
    have eq : A * I = {x | W x = w}.indicator A := by
      ext x
      by_cases hx : W x = w <;> simp [I,hx]
    rw [eq]
    exact ia.indicator read
  have eq : μ[A*I|m] =ᵐ[μ] B := by
    refine (condExp_mul_of_stronglyMeasurable_left ma.stronglyMeasurable prod ii).trans ?_
    filter_upwards [h w] with x hx
    exact congrArg (A x * ·) hx.symm
  exact ⟨prod,integrable_condExp.congr eq,(integral_congr_ae eq.symm).trans
    (integral_condExp sub)⟩

end Posterior
end CutOverlaps.Dictionary
