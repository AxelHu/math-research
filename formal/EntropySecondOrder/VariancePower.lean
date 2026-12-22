import EntropySecondOrder.Plain
import EntropySecondOrder.Equality

/-!
# Quadratic corrections under a variance criterion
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

theorem variance_corrected (h : Criterion F j₀ w) {c : ℝ} (hc : 63 ≤ c)
    (hh : 0 < (F j₀).H) :
    let T := min (exp (F j₀).H) c
    (∑ j, w j * corrected T (F j).L) ≤ exp (2*(F j₀).H) + T*((∑ j, w j)-1) := by
  obtain ⟨D,_⟩ := h.realization.2
  exact adaptive_bound (by linarith : 1 < c) hh D.part_le (variance_splice h hc)

theorem variance_corrected_strict (h : Criterion F j₀ w) {c : ℝ} (hc : 63 < c)
    (hh : 0 < (F j₀).H) (hw : 1 < ∑ j, w j) (hL : ∀ j, 0 < (F j).L) :
    let T := min (exp (F j₀).H) c
    (∑ j, w j * corrected T (F j).L) < exp (2*(F j₀).H) + T*((∑ j, w j)-1) := by
  obtain ⟨D,_⟩ := h.realization.2
  exact adaptive_strict (by linarith : 1 < c) hh D.part_le
    (strict_of_active D (variance_splice h hc.le)
      (fun he => ((variance_splice_eq_iff h hc hh).mp he).1) hw hL)

theorem variance_second_order (h : Criterion F j₀ w) (hw : 1 ≤ ∑ j, w j) :
    (∑ j, w j * exp (2*(F j).L)) ≤ exp (2*(F j₀).H) + 64*((∑ j, w j)-1) := by
  obtain ⟨D,_⟩ := h.realization.2
  exact plain D (variance_splice h le_rfl) hw

theorem variance_second_order_strict (h : Criterion F j₀ w) (hw : 1 < ∑ j, w j) :
    (∑ j, w j * exp (2*(F j).L)) < exp (2*(F j₀).H) + 64*((∑ j, w j)-1) := by
  obtain ⟨D,_⟩ := h.realization.2
  exact plain_strict D (variance_splice h le_rfl) hw

end EntropySecondOrder
