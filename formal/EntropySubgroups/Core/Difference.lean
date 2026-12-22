import EntropySubgroups.Core.Typical
import EntropySubgroups.Information.Gain
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# From information fluctuations to a small difference set

Every typical difference has a lower bound on its correlation. Since
correlation has total mass one, these lower bounds can be summed directly.
The entropy of the original law cancels in the resulting doubling ratio.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss
open scoped Pointwise

namespace EntropySubgroups.Core

variable {G : Type*} [AddCommGroup G] [Fintype G]
    {p q : G → ℝ} {H b : ℝ} {A : Finset G}

theorem Typical.nonempty (hA : Typical p q H b A) : A.Nonempty := by
  by_contra h
  have hh := hA.half
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hh
  norm_num at hh

theorem Typical.log_card (hA : Typical p q H b A) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) : log A.card ≤ H+b := by
  have low (x) (hx : x ∈ A) : exp (-(H+b)) ≤ p x := by
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log (hA.pos x hx))
    linarith only [(abs_le.mp (hA.center x hx)).2]
  have h := (card_nsmul_le_sum A p _ low).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => hp x)).trans_eq hp1)
  rw [nsmul_eq_mul, exp_neg, mul_inv_le_iff₀ (exp_pos _), one_mul] at h
  exact (log_le_iff_le_exp (by exact_mod_cast hA.nonempty.card_pos)).mpr h

private theorem Typical.lower_card (hA : Typical p q H b A) :
    1/2 ≤ A.card * exp (-H+b) := by
  have high (x) (hx : x ∈ A) : p x ≤ exp (-H+b) := by
    refine (exp_log (hA.pos x hx)).symm.trans_le (exp_le_exp.mpr ?_)
    linarith only [(abs_le.mp (hA.center x hx)).1]
  simpa only [nsmul_eq_mul] using hA.half.trans (sum_le_card_nsmul A p _ high)

variable [DecidableEq G]

theorem Typical.difference_card (hA : Typical p q H b A)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hpos : ∀ x y, 0 < p x → 0 < p y → 0 < q (x+y))
    (hb : 1 ≤ b) (hcenter : ∑ x, p x * |-log (p x) - H| ≤ b/50) :
    ((A-A).card : ℝ) ≤ exp (5*b) * A.card := by
  have hpoint (d) (hd : d ∈ A-A) : 1/2 ≤ exp (H+b) * correlation q d := by
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_sub.mp hd
    exact hA.correlation_lower hp hp1 hq hpos (zero_lt_one.trans_le hb) hcenter ha hc
  have htotal : ∑ d ∈ A-A, correlation q d ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans_eq (correlation_total hq1)
    exact fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _) (hq _)
  have hcard := card_nsmul_le_sum (A-A) (fun d => exp (H+b) * correlation q d) _ hpoint
  rw [nsmul_eq_mul, ← mul_sum] at hcard
  have hd := hcard.trans (mul_le_mul_of_nonneg_left htotal (exp_pos _).le)
  have ha := mul_le_mul_of_nonneg_left hA.lower_card (exp_pos (H+b)).le
  calc
    _ ≤ 2 * exp (H+b) := by linarith only [hd]
    _ ≤ 4 * (exp (H+b) * (A.card * exp (-H+b))) := by linarith only [ha]
    _ = 4 * exp (2*b) * A.card := by
      rw [mul_left_comm (exp (H+b)), ← exp_add, show H+b+(-H+b) = 2*b by ring]
      ring
    _ ≤ exp (3*b) * exp (2*b) * A.card := by
      have h4 : 4 ≤ exp (3*b) := by linarith only [hb, add_one_le_exp (3*b)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (exp_pos _).le)
        (by positivity)
    _ = _ := by rw [← exp_add, show 3*b+2*b=5*b by ring]

/-- A half-mass set with controlled logarithmic size and difference ratio,
with no assumption that the original labels give distinct values. -/
theorem exists_small_difference_set {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Y : Ω → G) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    ∃ A : Finset G, A.Nonempty ∧
      1/2 ≤ (∑ i, if Y i ∈ A then w i else 0) ∧
      log A.card ≤ discreteEntropy w Y + 100 * (doubling w Y + 2) ∧
      ((A-A).card : ℝ) ≤ exp (5 * (100 * (doubling w Y + 2))) * A.card := by
  let b := 100 * (doubling w Y + 2)
  have hk : 0 ≤ doubling w Y := gain_nonneg w w Y Y hw hs hw hs
  have hb : 1 ≤ b := by unfold b; linarith
  have hm := mean_row w Y hw hs
  have hd := mean_centered (law w Y) (pairLaw w Y) (law_nonneg w Y hw)
    (law_total w Y hs) (law_entropy w Y)
  have hcenter : ∑ x, law w Y x * |-log (law w Y x) - discreteEntropy w Y| ≤ b/50 := by
    unfold b
    linarith only [hm, hd]
  obtain ⟨A, hA⟩ := exists_typical (q := pairLaw w Y) (law_nonneg w Y hw)
    (law_total w Y hs) (zero_lt_one.trans_le hb) hcenter (by unfold b; linarith only [hm])
  exact ⟨A, hA.nonempty, hA.half.trans_eq (law_event w Y A),
    hA.log_card (law_nonneg w Y hw) (law_total w Y hs),
    hA.difference_card (law_nonneg w Y hw) (law_total w Y hs)
      (pairLaw_nonneg w Y hw) (pairLaw_total w Y hs) (fun _ _ => pairLaw_pos w Y hw)
      hb hcenter⟩

end EntropySubgroups.Core
