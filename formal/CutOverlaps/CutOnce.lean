import CutOverlaps.CutDispersion

/-! Convert each scalar input to a conditional entropy
estimate for the actual tuple and its vector sum. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K)) {c : ℝ}

def fee (nn : 0 ≤ c) (n : ℕ) :=
  (pairs (accountAt p n)).times (24*c) (by positivity)

theorem local_tests (nn : 0 ≤ c) (scalar : Scalar (copies p) c) (n : ℕ) :
    Cuts (copies p) (label (aggregate p)) (rectangle p) (coordinate p) (size n)
      (fee p nn n) := by
  rintro C ok box ⟨i,k⟩ a
  exact cost scalar nn (accountAt p n) C n i _ _ (independent p ok i k)
    _ (reads p i k) (one_cost p box i k) (rest_cost p box i k) a

theorem budget (nn : 0 ≤ c) (n : ℕ) :
    ∑ h ∈ range n, fee p nn h Set.univ ≤
      24*c*collisions (Dyadic.euclidean K).ordinary p := by
  have le := root_cost (Dyadic.euclidean K) p (accountAt p) (account_total p) (range n)
  change (∑ h ∈ range n, 24*c*pairs (accountAt p h) Set.univ) ≤ _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left le (by positivity)

theorem cumulative (nn : 0 ≤ c) (scalar : Scalar (copies p) c)
    (bounded : ∀ i, Dyadic.supported (Dyadic.ball K) (p i)) :
    entropy (copies p) Set.univ (label (tuple p)) (label (aggregate p)) ≤
      48*c*(m:ℝ)*Fintype.card K*collisions (Dyadic.euclidean K).ordinary p +
      3*(m:ℝ)*Fintype.card K := by
  obtain ⟨n,h⟩ := (adaptive (read p) (stable p) (local_tests p nn scalar)
    (fun _ _ _ _ _ => Set.mem_univ _) (unit p bounded)).exists
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left (budget p nn n)
    (by positivity)) le_rfl)).trans_eq ?_
  rw [probReal_univ,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

end CutOverlaps.Dictionary.Narrow
