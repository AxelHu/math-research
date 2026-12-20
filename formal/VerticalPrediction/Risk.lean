import VerticalPrediction.Forecast
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Best mean square prediction risk on finite words

The loss uses an infimum over all coefficients for each word. Thus
the predictor may be compared pointwise with any family of candidates.
-/

namespace VerticalPrediction

open MeasureTheory Filter
noncomputable section

namespace Forecast

variable (p : Forecast)

def loss (b a : ℤ) (c : (i : Fin p.width) → Fin (p.degree i) → ℂ) :=
  discrepancy (2^(p.gap+1)) (packet p.frequencies c)
    (fun j => template (p.gap+1) p.offset (p.twist b) a j - p.base b j) /
      (2:ℝ)^(p.gap+1)

def best (b a : ℤ) := ⨅ c, p.loss b a c

lemma loss_nonneg (b a : ℤ) (c : (i : Fin p.width) → Fin (p.degree i) → ℂ) : 0 ≤ p.loss b a c :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma best_nonneg (b a : ℤ) : 0 ≤ p.best b a := le_ciInf (p.loss_nonneg b a)

lemma best_le (b a : ℤ) (c : (i : Fin p.width) → Fin (p.degree i) → ℂ) :
    p.best b a ≤ p.loss b a c := by
  refine ciInf_le (f := p.loss b a) ?_ c
  exact ⟨0,by rintro _ ⟨e,rfl⟩; exact p.loss_nonneg b a e⟩

lemma rejection_cost {b a : ℤ} (h : ¬ p.accepts b a) : 1 ≤ 272 * p.best b a := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 272)]
  refine le_ciInf fun c => ?_
  rw [loss, div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
  have hh := not_le.mp (fun hfit => h ⟨c,hfit⟩)
  push_cast at hh
  exact hh.le.trans_eq (mul_comm _ _)

def score (n : ℕ) (x : ℝ) := p.best (p.future n x) (cell (p.gap+1) x)

def record (n : ℕ) (x : ℝ) := (p.future n x, cell (p.gap+1) x)

lemma record_meas (n : ℕ) : Measurable (p.record n) :=
  ((cell_measurable n).comp (shift_measurable _)).prodMk (cell_measurable _)

lemma record_set (n : ℕ) (P : ℤ → ℤ → Prop) :
    MeasurableSet {x | P (p.future n x) (cell (p.gap+1) x)} := by
  let S := {v : ℤ × ℤ | P v.1 v.2}
  change MeasurableSet (p.record n ⁻¹' S)
  exact (Set.to_countable S).measurableSet.preimage (p.record_meas n)

lemma rejects_meas (n : ℕ) : MeasurableSet (p.rejects n) :=
  p.record_set n (fun b a => ¬ p.accepts b a)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma score_int (n : ℕ) : Integrable (p.score n) μ := by
  let g (v : ℤ × ℤ) := p.best v.1 v.2
  let S := (Set.Ico (0:ℤ) (2^n)) ×ˢ (Set.Ico (0:ℤ) (2^(p.gap+1)))
  have h : S.Finite := (Set.finite_Ico _ _).prod (Set.finite_Ico _ _)
  obtain ⟨M,hM⟩ := (h.image g).bddAbove
  refine Integrable.of_bound (((measurable_of_countable g).comp
    (p.record_meas n)).aestronglyMeasurable) M (Eventually.of_forall fun x => ?_)
  change ‖p.best _ _‖ ≤ M
  rw [Real.norm_eq_abs, abs_of_nonneg (p.best_nonneg _ _)]
  exact hM ⟨p.record n x,⟨cell_bounds n _,cell_bounds _ _⟩,rfl⟩

def risk (μ : Measure ℝ) (n : ℕ) := ∫ x, p.score n x ∂μ

omit [IsFiniteMeasure μ] in
lemma risk_nonneg (n : ℕ) : 0 ≤ p.risk μ n :=
  integral_nonneg fun _ => p.best_nonneg _ _

lemma rejection_bound (n : ℕ) : μ.real (p.rejects n) ≤ 272 * p.risk μ n := by
  rw [← integral_indicator_one (p.rejects_meas n), risk, ← integral_const_mul]
  refine integral_mono ((integrable_const (1:ℝ)).indicator (p.rejects_meas n))
    ((p.score_int n).const_mul _) (fun x => ?_)
  by_cases hx : x ∈ p.rejects n
  · rw [Set.indicator_of_mem hx]
    exact p.rejection_cost hx
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (by norm_num) (p.best_nonneg _ _)

end Forecast

theorem summable_risk_atomic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : MeasurePreserving (shift 1) μ μ) (p : ℕ → Forecast)
    (hs : Summable (fun n => (p n).risk μ n)) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 :=
  forecast_atomic h p (Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun n => (p n).rejection_bound n) (hs.mul_left 272))

end
end VerticalPrediction
