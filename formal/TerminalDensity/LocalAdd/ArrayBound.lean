import TerminalDensity.LocalAdd.ArrayIntegral

/-! Integrating both mesh directions leaves a single copy of each reflected fee,
two copies of each variation increment, and at most four boundary cells per row. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd
namespace ArrayTransfer

variable {N : ℕ} {E : ℕ → ℝ} {ε y : ℝ}

theorem row_le (hn : 0 < N) (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    (α : ℕ → ℝ) (R : ℕ → ℕ) (p i : ℕ) (hy : y ∈ Ico (0 : ℝ) 1) :
    ε * (∫ x in (0 : ℝ)..y, arrayIn N i ε α x * arrayActive N E y *
      (1 - arrayOut N p i R (2*y-x))) ≤ rowBudget N p α R E ε ⌊(N : ℝ)*y⌋₊ := by
  have hrow := entry_profile (arrayIn_profile N i ε α) (arrayOut_profile N p i R)
    (arrayActive_profile N hE) y
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (majorant_le hn he p α R E _ y)
  refine row_mono hy.1 ?_ (majorant_int _ _ _ _ _ _ _ _) (majorant_nn he hE _ _ _ _ _ _)
    (fun _ hx => point_bound hn he hE α R p i hy hx)
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le hy.1).mp
    ((hrow.ii 0 y).const_mul ε)

theorem weighted_le (hn : 0 < N) (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    (α : ℕ → ℝ) (R : ℕ → ℕ) (p i : ℕ) :
    ε * losses (arrayIn N i ε α) (arrayOut N p i R) (arrayActive N E) ≤
      (∑ u ∈ Finset.range N, rowBudget N p α R E ε u) / (N : ℝ) := by
  have hrows := rows_integrable (arrayIn_profile N i ε α) (arrayOut_profile N p i R)
    (arrayActive_profile N hE)
  have nn := rowBudget_nn he hE N p α R
  rw [losses, ← intervalIntegral.integral_const_mul,
    ← charge_sum hn (Finset.range N) id (rowBudget N p α R E ε)]
  refine row_mono zero_le_one (Integrable.const_mul hrows ε) (charge_int _ _ _ _)
    (charge_nn _ _ _ nn) ?_
  intro v hv
  exact (row_le hn he hE α R p i hv).trans
    (single_charge hn nn (Finset.mem_range.mpr (index_lt hn hv)) hv.1 (idx := id) rfl)

theorem budget_sum (hn : 0 < N) (p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ)
    (E : ℕ → ℝ) (ε : ℝ) :
    (∑ u ∈ Finset.range N, rowBudget N p α R E ε u) / (N : ℝ) =
      ε * (4/(N : ℝ)) + arrayError N p α R E / (N : ℝ)^2 +
      2 * (arrayTV N α / (N : ℝ)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  unfold rowBudget arrayError fee
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

end ArrayTransfer

theorem array_losses_nn {N p i : ℕ} {α : ℕ → ℝ} {R : ℕ → ℕ} {E : ℕ → ℝ} {ε : ℝ}
    (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1) :
    0 ≤ losses (arrayIn N i ε α) (arrayOut N p i R) (arrayActive N E) := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro y hy
  have hr := ArrayTransfer.entry_profile (arrayIn_profile N i ε α) (arrayOut_profile N p i R)
    (arrayActive_profile N hE) y
  exact intervalIntegral.integral_nonneg hy.1 (fun x _ => hr.nn x)

/-- Finite reflection estimate for any row weights in the unit interval.
No smallness, rank upper bound, or support hypothesis is used at this stage. -/
theorem array_losses_le {N p i : ℕ} {α : ℕ → ℝ} {R : ℕ → ℕ} {E : ℕ → ℝ} {ε : ℝ}
    (hn : 0 < N) (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1) :
    losses (arrayIn N i ε α) (arrayOut N p i R) (arrayActive N E) ≤
      4/(N : ℝ) + (arrayError N p α R E / (N : ℝ)^2 + 2*(arrayTV N α / (N : ℝ)))/ε := by
  have h := ArrayTransfer.weighted_le hn he hE α R p i
  rw [ArrayTransfer.budget_sum hn] at h
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_add, mul_div_cancel₀ _ he.ne']
  linarith only [h]

end TerminalDensity.LocalAdd
