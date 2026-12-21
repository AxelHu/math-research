import CutOverlaps.CutTable

/-! A common scale inequality with the constants of
the scalar input displayed explicitly. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K)) {c : ℝ}

theorem adding (nn : 0 ≤ c) (scalar : Scalar (copies p) c)
    (bounded : ∀ i, Dyadic.supported (Dyadic.ball K) (p i)) :
    ∑ i, (p i).information ≤ sumEntropy p +
      (48*c*(m:ℝ)*Fintype.card K*collisions (Dyadic.euclidean K).ordinary p +
      3*(m:ℝ)*Fintype.card K) := by
  let X := label (tuple p)
  let Y := label (aggregate p)
  have chain := balance (copies p) univ X (blank _) Y
  rw [pair_unit,pair_unit] at chain
  rw [←table_entropy]
  exact (le_add_of_nonneg_right (entropy_nonneg (copies p) MeasurableSet.univ Y X)).trans
    (chain.le.trans (add_le_add le_rfl (cumulative p nn scalar bounded)))

theorem correlations_nonnegative :
    0 ≤ collisions (Dyadic.euclidean K).ordinary p := by
  have h := root_cost (Dyadic.euclidean K) p (accountAt p) (account_total p) ∅
  simpa only [Finset.sum_empty] using h

end CutOverlaps.Dictionary.Narrow
