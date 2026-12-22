import EntropySecondOrder.Variants
import EntropyIncrements.Variance.Factors

/-!
# Statements using the actual conditional expectation

These are the variance theorem and its equality case with the
conditional means expanded as averages over independent remainders.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

open EntropyIncrements.Gauss.Factors

universe u v
variable {G : Type v} [AddCommGroup G] [IsAddTorsionFree G]
    {J : Type*} [Fintype J] {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}

variable (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, (F j).same (F j₀))
    (hv : ∀ f : G → ℝ, Bounded f →
      (∑ j, w j * (F j).law.variance ((F j).conditional f)) ≤
        (F j₀).law.variance (f ∘ (F j₀).Y))
include hw hs hv

theorem convolution_splice {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, w j * splice c (exp (F j).L)) ≤ splice c (exp (F j₀).H) :=
  variance_splice (criterion_of_conditional hw hs hv) hc

theorem convolution_splice_eq_iff {c : ℝ} (hc : 63 < c) (hh : 0 < (F j₀).H) :
    ((∑ j, w j * splice c (exp (F j).L)) = splice c (exp (F j₀).H)) ↔
      RealData.activeWeight w (fun j => (F j).L) = 1 ∧
      ∀ j, 0 < w j → 0 < (F j).L → ∀ a b, (F j).X false a = (F j).X false b :=
  variance_splice_eq_iff (criterion_of_conditional hw hs hv) hc hh

theorem convolution_corrected {c : ℝ} (hc : 63 ≤ c) (hh : 0 < (F j₀).H) :
    let T := min (exp (F j₀).H) c
    (∑ j, w j * corrected T (F j).L) ≤ exp (2*(F j₀).H) + T*((∑ j, w j)-1) :=
  variance_corrected (criterion_of_conditional hw hs hv) hc hh

theorem convolution_corrected_strict {c : ℝ} (hc : 63 < c) (hh : 0 < (F j₀).H)
    (hmass : 1 < ∑ j, w j) (hL : ∀ j, 0 < (F j).L) :
    let T := min (exp (F j₀).H) c
    (∑ j, w j * corrected T (F j).L) < exp (2*(F j₀).H) + T*((∑ j, w j)-1) :=
  variance_corrected_strict (criterion_of_conditional hw hs hv) hc hh hmass hL

end EntropySecondOrder
