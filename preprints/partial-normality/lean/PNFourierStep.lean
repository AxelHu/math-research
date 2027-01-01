import PNJoint

/-! # Fourier cancellation under one-scale nonconcentration of the weighted slopes -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace LocalPhase

/-- The loss depends only on b, a and the arbitrarily prescribed growth r.
The original sample supplies the normalized slope law. No estimate on
the nonlinear oscillatory integral is required among the hypotheses. -/
theorem fourier_step {b : ℕ} (hb : 1 < b) {a : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ (n : ℕ) (G : LocalPhase b (n+1)) (P : Digits b a),
      (∀ᵐ y ∂(P.tail 0), y ∈ Set.Icc (0:ℝ) 1) →
      ∀ (τ : Measure ℝ) [IsProbabilityMeasure τ],
      let μ := τ.prod (P.tail 0)
      let ν := G.law μ
      ∀ L : ℝ, 0 ≤ L →
      (∀ z : ℤ, ν.real {x | |(b:ℝ)^n*x-z| ≤ 1/2} ≤ L) →
      ‖G.integral μ‖ ≤ ν.real Set.univ * t^n + 2*r^n*L +
        (G.ampErr + 2*Real.pi*G.phaseErr) := by
  obtain ⟨D,eq⟩ := shared hb ha ha'
  obtain ⟨t,ht,ht',bound⟩ := D.slope_average hb hr
  refine ⟨t,ht,ht',?_⟩
  intro n G P hi τ _ μ ν L hL boxes
  letI := P.prob 0
  haveI : IsFiniteMeasure ν := G.finite_law (τ.prod (P.tail 0))
  have est := bound n ν (G.inside μ) L hL boxes
  exact (G.comparison hb ha P hi D eq τ).trans (add_le_add est le_rfl)

end LocalPhase

end Normality
