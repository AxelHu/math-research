import EntropySecondOrder.Plain
import EntropySecondOrder.Equality

/-!
# Quadratic corrections and ordinary powers for products
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : I → Type*} {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {w : ∀ i, Ω i → ℝ} (X : ∀ i, Ω i → G)

variable (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)

include hw hs he hlam hpack

theorem fractional_corrected {c : ℝ} (hc : 63 ≤ c)
    (hh : 0 < subsetEntropy w X univ) :
    let T := min (exp (subsetEntropy w X univ)) c
    (∑ j, lam j * corrected T (subsetEntropy w X (block j)))
      ≤ exp (2*subsetEntropy w X univ) + T*((∑ j, lam j)-1) := by
  obtain ⟨D,_⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact adaptive_bound (by linarith : 1 < c) hh D.part_le
      (fractional_splice X hw hs he block lam hlam hpack hc)

theorem fractional_corrected_strict {c : ℝ} (hc : 63 < c)
    (hh : 0 < subsetEntropy w X univ) (hmass : 1 < ∑ j, lam j) (hL : ∀ j, 0 < subsetEntropy w X (block j)) :
    let T := min (exp (subsetEntropy w X univ)) c
    (∑ j, lam j * corrected T (subsetEntropy w X (block j)))
      < exp (2*subsetEntropy w X univ) + T*((∑ j, lam j)-1) := by
  obtain ⟨D,_⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact adaptive_strict (by linarith : 1 < c) hh D.part_le
    (strict_of_active D (fractional_splice X hw hs he block lam hlam hpack hc.le)
      (fun hcase => ((fractional_splice_eq_iff X hw hs he block lam hlam hpack hc hh).mp hcase).1) hmass hL)

theorem fractional_second_order (hmass : 1 ≤ ∑ j, lam j) :
    (∑ j, lam j * exp (2*subsetEntropy w X (block j)))
      ≤ exp (2*subsetEntropy w X univ) + 64*((∑ j, lam j)-1) := by
  obtain ⟨D,_⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact plain D (fractional_splice X hw hs he block lam hlam hpack le_rfl) hmass

theorem fractional_second_order_strict (hmass : 1 < ∑ j, lam j) :
    (∑ j, lam j * exp (2*subsetEntropy w X (block j)))
      < exp (2*subsetEntropy w X univ) + 64*((∑ j, lam j)-1) := by
  obtain ⟨D,_⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact plain_strict D (fractional_splice X hw hs he block lam hlam hpack le_rfl) hmass

end EntropySecondOrder
