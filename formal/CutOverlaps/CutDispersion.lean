import CutOverlaps.CutRemainder

/-! The local distances are all charged to restrictions
of the same original profile, including the other summands
in the scalar test. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K)) {n : ℕ} {C : Set (Samples p)}

def accountAt (n : ℕ) (i : Fin m) :=
  allocation (copies p) (Dyadic.euclidean K) (p i) (fun x => x i) n

theorem account_total (n : ℕ) (i : Fin m) :
    accountAt p n i Set.univ = (Dyadic.euclidean K).ordinary (p i) n :=
  allocation_total _ _ _ _ _ (measurePreserving_eval (fun j => (p j).mass) i)

theorem one_cost (box : fits (coordinate p) (size n) C) (i : Fin m) (k : K) :
    (2:ℝ)^n*spread (copies p) C (component p i k) ≤
      2*(copies p).real C * accountAt p n i C :=
  (mul_le_mul_of_nonneg_left (coordinate_le p C i k) (by positivity : 0 ≤ (2:ℝ)^n)).trans
    (allocate (copies p) (Dyadic.euclidean K) (p i) (fun x => x i) n C (fun l => box (i,l)))

theorem rest_cost (box : fits (coordinate p) (size n) C) (i : Fin m) (k : K) :
    (2:ℝ)^n*spread (copies p) C (rest p i k) ≤
      2*(copies p).real C * ∑ j ∈ univ.erase i, accountAt p n j C := by
  have h := spread_add (copies p) C (univ.erase i) (fun j => component p j k)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j _ => one_cost p box j k

end CutOverlaps.Dictionary.Narrow
