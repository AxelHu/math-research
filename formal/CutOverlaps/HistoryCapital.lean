import CutOverlaps.HistoryBank

/-! A sequence of settled conditional exponential tests has total
expected value at most s times the relative entropy of the laws,
where s is the prediction horizon. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.History

open MeasureTheory Cells Real
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    {s : ℕ} (hs : 0 < s) {f : ℕ → F → ℝ} {D : ℕ → Cells F}
    {P Q : Measure F} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def localBound (Q : Measure F) (D : ℕ → Cells F) (f : ℕ → F → ℝ) :=
  ∀ n x, (∫ y in (D n).atPoint x, exp (f n y) ∂Q) ≤ Q.real ((D n).atPoint x)

theorem step (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (seen : adapted f D (s := s)) (h : localBound Q D f) (n : ℕ) :
    (∫ y, exp (bank hs f (n+s) y) ∂Q) ≤ ∫ y, exp (bank hs f n y) ∂Q := by
  have partition (g : F → ℝ) :
      (∫ y, g y ∂Q) = ∑ B ∈ (D n).parts, ∫ y in B, g y ∂Q := by
    simpa only [Set.univ_inter,Measure.restrict_univ] using
      (D n).integral_sum Q MeasurableSet.univ (f := g) Integrable.of_finite
  rw [partition,partition (fun y => exp (bank hs f n y))]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨x,rfl⟩ := (D n).represented hb
  have early_eq : Set.EqOn (fun y => exp (bank hs f n y))
      (fun _ => exp (bank hs f n x)) ((D n).atPoint x) :=
    fun y hy => congrArg exp (observable hs f D nest seen n x y hy)
  have later_eq : Set.EqOn (fun y => exp (bank hs f (n+s) y))
      (fun y => exp (bank hs f n x) * exp (f n y)) ((D n).atPoint x) := by
    intro y hy
    dsimp only
    rw [deposit,exp_add,observable hs f D nest seen n x y hy]
  rw [setIntegral_congr_fun ((D n).meas x) early_eq,
    setIntegral_congr_fun ((D n).meas x) later_eq,integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_comm (Q.real _)]
  exact mul_le_mul_of_nonneg_left (h n x) (exp_pos _).le

theorem bound (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (seen : adapted f D (s := s)) (h : localBound Q D f) (n : ℕ) :
    (∫ y, exp (bank hs f n y) ∂Q) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : s ≤ n
    · have hstep := step hs nest seen h (n-s)
      rw [Nat.sub_add_cancel hn] at hstep
      exact hstep.trans (ih (n-s) (by omega))
    simp [early hs f (lt_of_not_ge hn)]

include hs in
theorem charge (dom : Predict.covers P Q)
    (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (seen : adapted f D (s := s)) (h : localBound Q D f) (N : ℕ) :
    ∑ t ∈ range N, (∫ x, f t x ∂P) ≤ (s:ℝ)*Predict.cost P Q := by
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [portfolio hs f N]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have one (j : ℕ) : (∫ x, bank hs f (N+j) x ∂P) ≤ Predict.cost P Q := by
    have e := Predict.relative dom (bank hs f (N+j)) 0
      (by rw [exp_zero]; exact bound hs nest seen h _)
    rwa [add_zero] at e
  exact (sum_le_sum fun j _ => one j).trans_eq (by simp)

end CutOverlaps.Dictionary.History
