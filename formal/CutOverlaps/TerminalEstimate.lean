import CutOverlaps.TerminalBoard

noncomputable section

/-! A bound uniform over the choice of test positions.
Only the constant per-block payment is paid once for
each member of that set. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Frames
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P]

def reserve (K : Type*) [Fintype K] (η : ℝ) (n l t : ℕ) :=
  (t:ℝ) * ((2:ℝ)^(Transfer.width K+1)*extent K) +
    32*((2:ℝ)^(Transfer.width K+1)*(shifts K*amount p P K η n) +
      (2:ℝ)⁻¹^l * (shifts K*(5*Fintype.card K*separate p)))

theorem test_bill (η : ℝ) (n l : ℕ) (S : Finset (Fin m)) (x : Samples p) :
    ∑ i ∈ S, w.bill p η n l i x ≤
      (S.card:ℝ)*((2:ℝ)^(Transfer.width K+1)*extent K) +
      32*((2:ℝ)^(Transfer.width K+1)*(∑ i, w.cheap p η n i x) +
        (2:ℝ)⁻¹^l * (∑ i, w.total p i x)) := by
  simp only [bill,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => w.cheap_nn p η n i x))
      (by positivity)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => w.total_nn p i x))
    (by positivity)

theorem expected_bill (law : Predict.marginals p P)
    {n : ℕ} (room : ∀ x, w.stop (w.marks p x) ≤ n)
    {η : ℝ} (hn : 0 ≤ η) (l : ℕ) (S : Finset (Fin m)) :
    (∫ x, ∑ i ∈ S, w.bill p η n l i x ∂P) ≤ reserve p P K η n l S.card := by
  refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite
    (w.test_bill p η n l S)) ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const_mul,reserve]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (w.cheap_price p P law room hn) (by positivity))
      (mul_le_mul_of_nonneg_left (w.total_price p P law) (by positivity))) (by norm_num))

end CutOverlaps.Dictionary.Frames

/-! One finite sparse-resolution implication with
all numerical constants. The entropy of the translation
posterior is identified separately by View.reward. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.View
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ} {w : Frames E L K m}
    (v : View w) (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P]

theorem transfer (law : Predict.marginals p P)
    {n : ℕ} (room : ∀ x, w.stop (w.marks p x) ≤ n)
    {η : ℝ} (hn : 0 ≤ η) (l : ℕ) (S : Finset (Fin m))
    (ready : ∀ i ∈ S, w.ready p i) :
    (∫ x, ∑ i ∈ S, v.tail p η n P l i x ∂P) ≤
      Board.factor K * Frames.reserve p P K η n l S.card := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine (sum_le_sum fun i hi => v.expected p η n P l i (ready i hi)).trans ?_
  rw [←mul_sum,←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact mul_le_mul_of_nonneg_left (w.expected_bill p P law room hn l S)
    (by unfold Board.factor; positivity)

theorem information (η : ℝ) (n : ℕ) (S : Finset (Fin m)) :
    (∫ x, ∑ i ∈ S, (v.draw p η n P i x).information ∂P) =
      ∑ i ∈ S, Cells.entropy P Set.univ (label (v.value p i)) (w.data p η n i) := by
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun i _ => v.reward p η n P i

end CutOverlaps.Dictionary.View
