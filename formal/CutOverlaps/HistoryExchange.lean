import CutOverlaps.HistoryTilt

/-! A two-sided transfer estimate. Each reveal uses the conditional
reference expectation, but that prediction is averaged under the
true law, with no uniform comparison of cylinder masses. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.History

open MeasureTheory Real Cells
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    {P Q : Measure F} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℕ → Cells F} {X : ℕ → F → ℝ} {s : ℕ}

theorem exchange (hs : 0 < s) (dom : Predict.covers P Q)
    (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (live : ∀ t x, 0 < Q.real ((D t).atPoint x))
    (unit : ∀ t x, 0 ≤ X t x ∧ X t x ≤ 1) (seen : adapted X D (s := s))
    (v : ℝ) (N : ℕ) :
    v * ∑ t ∈ range N, (∫ x, X t x ∂P) ≤
      (exp v-1) * (∑ t ∈ range N, ∫ x, forecast Q D X t x ∂P) +
        (s:ℝ) * Predict.cost P Q := by
  have future : adapted (tilt Q D X v) D (s := s) := by
    intro t x y hy
    have h := nest t (t+s) (Nat.le_add_right _ _) x hy
    rw [tilt,tilt,seen t x y hy,forecast,forecast,(D t).stable h]
  have e := charge hs dom nest future (tilted Q D X live unit v) N
  simp only [tilt,integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul,sum_sub_distrib,←mul_sum] at e
  linarith only [e]

def indicator (B : Set F) (x : F) : ℝ := if x ∈ B then 1 else 0

theorem average (Q : Measure F) [IsProbabilityMeasure Q] (C B : Set F) :
    Predict.mean Q C (indicator B) = Q.real (C ∩ B) / Q.real C := by
  have h : indicator B = B.indicator (fun _ => (1:ℝ)) := by
    ext x
    simp [indicator,Set.indicator]
  rw [Predict.mean,h,setIntegral_indicator (Set.toFinite B).measurableSet,
    setIntegral_const,smul_eq_mul,mul_one]

end CutOverlaps.Dictionary.History
