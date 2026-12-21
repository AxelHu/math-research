import CutOverlaps.TerminalDepth

/-! A global endpoint bound under the true law. Conditioning on the
full multiplier keeps the random natural depth fixed. -/

noncomputable section

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Window
open Transfer Cells Tariff Ledger

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] {Q : Measure F} [IsProbabilityMeasure Q]
    {D : ℕ} (w : Window Q K D)
    (P : Measure F) [IsProbabilityMeasure P]

theorem error_size {t u : ℕ} (le : t ≤ u) (x : F)
    (e : 2^u*dist (w.part t x) (w.point x) ≤ 1) :
    size (diff u (w.point x) (w.estimate t u x)) ≤ Tariff.dim K * (2+w.drift u x) := by
  refine (difference _ _ _).trans (mul_le_mul_of_nonneg_left ?_ dim_nn)
  have h : dist (w.part t x) (w.estimate t u x) ≤
      Ledger.scatter Q (w.history u) (w.part t) x := center_dist _ _ _ _ _
  have d := (dist_triangle_left (w.point x) (w.estimate t u x) (w.part t x)).trans
    (add_le_add le_rfl h)
  linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (2:ℝ)^u),
    e,w.paid t u le x]

theorem initial_size (t : ℕ) (x : F) :
    size (w.initial t x) ≤ Tariff.dim K*(2+w.drift t x) :=
  w.error_size le_rfl x (w.start t x)

theorem final_size (t : ℕ) (x : F) :
    size (w.finalError t x) ≤ Tariff.dim K*(2+w.drift (t+D) x) := by
  rw [finalError]
  split
  · rename_i h
    exact w.error_size (Nat.le_add_right _ _) x (w.stop t x h)
  simp only [Tariff.size,Pi.zero_apply,Int.cast_zero,abs_zero,zero_div,sum_const_zero]
  exact mul_nonneg dim_nn (add_nonneg (by norm_num) (w.drift_nn _ _))

theorem paid_error (u : ℕ) (Z : F → K → ℤ)
    (small : ∀ x, size (Z x) ≤ Tariff.dim K*(2+w.drift u x)) :
    price P Z ≤ Tariff.width K 0+Tariff.dim K*(2+∫ x, w.drift u x ∂P) := by
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite small
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul] at h
  exact (direct P Z).trans (add_le_add le_rfl h)

theorem one_bid (t : ℕ) :
    ∫ x, w.bid P t x ∂P ≤ (w.height P (t+D)-w.height P t) +
      (Tariff.width K 0+Tariff.dim K*(2+∫ x, w.drift t x ∂P)) +
      (Tariff.width K 0+Tariff.dim K*(2+∫ x, w.drift (t+D) x ∂P)) := by
  refine (test_mean P (w.history t) (w.proxy t) (limit K D)).trans ?_
  refine (Ledger.bridge P (w.first_known t) (w.last_known t)).trans ?_
  rw [Ledger.step P (w.ordered t) (w.root.fst _)]
  exact add_le_add (add_le_add le_rfl (w.paid_error P t _ (w.initial_size t)))
    (w.paid_error P (t+D) _ (w.final_size t))

variable {T : ℕ} {B : ℝ}

theorem bid_total (budget : ∀ b : ℕ,
    Ledger.total P T (fun t x => w.drift (t+b) x) ≤ B) :
    Ledger.total P T (w.bid P) ≤ D*w.finalCost P +
      T*(2*Tariff.width K 0 + 4*Tariff.dim K)+2*Tariff.dim K*B := by
  have a (b : ℕ) :
      ∑ t ∈ range T, (Tariff.width K 0+Tariff.dim K*(2+∫ x, w.drift (t+b) x ∂P)) ≤
      T*Tariff.width K 0+Tariff.dim K*(T*2+B) := by
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib,
      sum_const,card_range,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add_right (budget b) _) dim_nn)
  have r : (∑ i ∈ range D, (w.height P (T+i)-w.height P i)) ≤ D*w.finalCost P := by
    have e (i) : w.height P (T+i)-w.height P i ≤ w.finalCost P :=
      (sub_le_self _ (entropy_nonneg _ MeasurableSet.univ _ _)).trans (w.height_le P _)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range D) fun i _ => e i
  refine (sum_le_sum (s := range T) fun t _ => w.one_bid P t).trans ?_
  rw [sum_add_distrib,sum_add_distrib,Ledger.slide]
  exact (add_le_add (add_le_add r (a 0)) (a D)).trans_eq (by ring)

def fixed (K : Type*) [Fintype K] := 2+3*Tariff.width K 0+7*Tariff.dim K

theorem end_total (budget : ∀ b : ℕ,
    Ledger.total P T (fun t x => w.drift (t+b) x) ≤ B)
    (pos : 0 < D) (dom : Predict.covers P Q) :
    Ledger.total P T w.incurred ≤ D*w.finalCost P +
      T*fixed K+10*Tariff.dim K*B+2*risk D T K (Predict.cost P Q) := by
  unfold fixed
  linarith only [w.translated P budget pos dom,w.bid_total P budget]

end CutOverlaps.Dictionary.Window
