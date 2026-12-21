import CutOverlaps.ProjectionExchange

/-! A parameter may be chosen using a side label U that is not
predictable. Mix the exponential tests for all possible choices using
their actual label probabilities. One entropy of U pays for this
additional information in each residue class. -/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace CutOverlaps.Dictionary.History
open Packet Ledger

variable {F I : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (U : F → I)

theorem hidden_value (g : I → F → ℝ) (bound : ∀ i, (∫ x, exp (g i x) ∂P) ≤ 1) :
    (∫ x, g (U x) x ∂P) ≤ log 2 * price P U := by
  let J := univ.image U
  let w := density P U
  have totalw : ∑ i ∈ J, w i = 1 := by
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using
      (pool P U (fun _ => 1)).symm
  have cost : (∫ x, ∑ i ∈ J, w i*exp (g i x) ∂P) ≤ 1 := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    refine le_trans ?_ totalw.le
    refine sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right measureReal_nonneg (bound i)
  have live : ∀ᵐ x ∂P, 0 < w (U x) := Kernel.live (label U) P
  have bill : (∫ x, g (U x) x - log 2 * bits (w (U x)) + 1 ∂P) ≤
      ∫ x, ∑ i ∈ J, w i*exp (g i x) ∂P := by
    apply integral_mono_ae Integrable.of_finite Integrable.of_finite
    filter_upwards [live] with x hx
    have k : g (U x) x - log 2*bits (w (U x)) = log (w (U x)) + g (U x) x := by
      rw [bits,mul_div_cancel₀ _ log_two_pos.ne']
      ring
    rw [k]
    apply (add_one_le_exp _).trans
    rw [exp_add,exp_log hx]
    exact single_le_sum (f := fun i => w i*exp (g i x))
      (fun _ _ => mul_nonneg measureReal_nonneg (exp_pos _).le)
      (mem_image_of_mem _ (mem_univ _))
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const,probReal_univ,one_smul,←priced] at bill
  linarith only [bill,cost]

variable {s : ℕ} (hs : 0 < s) {f : I → ℕ → F → ℝ} {D : ℕ → Cells F}

include hs in
theorem hidden_charge (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (seen : ∀ i, adapted (f i) D (s := s)) (h : ∀ i, localBound P D (f i)) (T : ℕ) :
    total P T (fun t x => f (U x) t x) ≤ s * (log 2 * price P U) := by
  unfold total
  rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [portfolio hs _ T]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have u (j : ℕ) := hidden_value P U (fun i => bank hs (f i) (T+j))
    (fun i => bound hs nest (seen i) (h i) _)
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range s) (fun i _ => u i)

end CutOverlaps.Dictionary.History
