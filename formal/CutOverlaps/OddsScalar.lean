import CutOverlaps.OddsChoice

/-! Common-scale entropy loss on the Euclidean unit
ball with no threshold or grid assumptions. -/

noncomputable section
open scoped Classical
namespace CutOverlaps.Dictionary.Odds

variable (K : Type*) [Fintype K]

theorem uniform : Narrow.uniform K 72 :=
  fun _ p => scalar (Narrow.copies p)

def loss : Dyadic.Loss (Dyadic.euclidean K).three (Dyadic.ball K) :=
  Narrow.loss (by norm_num : (0:ℝ) ≤ 72) (uniform K)

theorem adding {m : ℕ} (p : Fin m → Law (EuclideanSpace ℝ K))
    (bounded : ∀ i, Dyadic.supported (Dyadic.ball K) (p i)) :
    ∑ i, (p i).information ≤ sumEntropy p +
      (3456*(m:ℝ)*Fintype.card K*collisions (Dyadic.euclidean K).ordinary p +
      3*(m:ℝ)*Fintype.card K) := by
  have h := Narrow.adding p (by norm_num : (0:ℝ) ≤ 72) (uniform K m p) bounded
  norm_num at h
  exact h

end CutOverlaps.Dictionary.Odds
