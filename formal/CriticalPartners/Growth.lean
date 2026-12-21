import CriticalPartners.Limits

/-! Counting the free bits on full prefixes. The lower bound remains useful
when the target dimension of the second measure is zero. -/

noncomputable section

namespace CriticalPartners

open Finset Real Filter
open scoped Topology

theorem fair_weight (ρ : ℕ → ℝ) :
    weight (probability (fun _ => 2⁻¹) ρ) = fun _ => 1 := by
  funext i
  unfold weight probability bits
  rw [max_eq_right (by norm_num : (1 : ℝ)/4 ≤ 2⁻¹),
    min_eq_right (by norm_num : (2 : ℝ)⁻¹ ≤ 3/4), binEntropy_two_inv,
    div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem fair_sign (t τ : ℝ) :
    GermSide (fun x => excess t x (2⁻¹)) τ 1 := by
  refine .inr ⟨2, fun _ => 1, analyticAt_const, by norm_num, Eventually.of_forall ?_⟩
  intro x
  unfold excess bits
  rw [binEntropy_two_inv, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

variable {D : ℕ} {t τ : ℝ} {g : ℕ → ℝ}

theorem free_abundance (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D)
    (hτ : |τ| = 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * guard (ratio g n) / 4 ≤
      ∑ i ∈ Ico 0 n, (free (rate D t τ (ratio g)) i : ℝ) := by
  obtain ⟨C, hC, hwin⟩ := analytic_window hg.ratio_limit hg.ratio_antitone
    hg.ratio_pos (SourceBudget.ratio_le g) ht ht'
    (q := fun _ => 2⁻¹) analyticAt_const rfl hτ (by norm_num : |(1 : ℝ)| = 1) (fair_sign t τ)
  have hD : 0 < D := by exact_mod_cast (lt_of_le_of_lt ht ht')
  filter_upwards [eventual_budget hg.ratio_limit hg.ratio_relation hg.cost
    zero_lt_one hC hD 1] with n hn
  have hcert := hwin 0 n (width n) (Nat.zero_le n) (width_covers n)
  have hpay := hn.2.2.2.2 0 (by simp)
  rw [fair_weight, window] at hcert
  simp only [deviation, one_mul, mul_one, Nat.sub_zero] at hcert hpay
  linarith only [hcert, hpay, mul_nonneg (Nat.cast_nonneg n) ht]

theorem many_guarded_bits (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D)
    (hτ : |τ| = 1) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Ico 0 n, (free (rate D t τ (ratio g)) i : ℝ)) * guard (ratio g n))
      atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let A := max B 0
  have ha : 0 ≤ A := le_max_right ..
  filter_upwards [free_abundance hg ht ht' hτ, hg.cost, eventually_ge_atTop 2,
    dominate_multiple hg.ratio_limit hg.ratio_relation (4 * A)] with n hn hcost h₂ hgap
  obtain ⟨hg₁, _⟩ := width_cost h₂ hcost
  have hv : 0 < guard (ratio g n) := rpow_pos_of_pos (hg.ratio_pos n) _
  apply (le_max_left B (0 : ℝ)).trans
  change A ≤ _
  linarith only [mul_le_mul_of_nonneg_right hn hv.le, hgap, mul_le_mul_of_nonneg_left hg₁ ha]

end CriticalPartners
