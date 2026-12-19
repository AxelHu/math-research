import EntropyIncidence.Rows
import EntropyIncidence.Columns

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {w : ι → κ → ℝ} {q s x m r : ℝ}

/-- The positive part of the exponential information score. -/
def positiveScore (w : ι → κ → ℝ) (q s : ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * tilt q (rows w i) * excess q (info w i j - s)

def lowWeight (w : ι → κ → ℝ) (s r : ℝ) : ℝ := ∑ i, ∑ j, lowMass w s r i j

theorem Joint.positive_above (h : Joint w) (hq : q ≤ 1) (hr : 0 ≤ r) (s : ℝ) :
    powerSum q (rows w) * (renyi q (cols w) - renyi q (rows w) - s) +
        penalty q r * lowWeight w s r ≤ positiveScore w q s := by
  apply le_trans (add_le_add (h.info_lower hq s) le_rfl)
  unfold lowWeight positiveScore
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h.low_cost hq hr s i j

theorem Joint.positive_below (h : Joint w) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (U : Finset κ)
    (hc : ∀ i, (((active (w i)) ∩ U).card : ℝ) ≤ exp (s+x))
    (hr : ∀ i, (((active (w i)) ∩ Uᶜ).card : ℝ) ≤ exp s)
    (hm : 0 < m) (hn : (U.card : ℝ) ≤ m) :
    positiveScore w q s ≤ 2 * powerSum q (rows w) +
      x * (highWeight w U s * exp ((1-q)*(-log (highWeight w U s) + log m))) := by
  have hu := h.high_power U hm hn hq hq' s
  apply le_trans _ (add_le_add (h.both_costs U hc hr q) (mul_le_mul_of_nonneg_left hu hx))
  unfold positiveScore
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc x]
  exact h.high_cost hq hq' hs hx U i j

/-- Finite information estimate with no tail-integral approximation.
The rows use at most exp s ordinary columns and exp (s+x) columns from U.
The lower tail and the exceptional submass are computed from the table. -/
theorem Joint.information_bound (h : Joint w) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hr : 0 ≤ r) (U : Finset κ)
    (hc : ∀ i, (((active (w i)) ∩ U).card : ℝ) ≤ exp (s+x))
    (hd : ∀ i, (((active (w i)) ∩ Uᶜ).card : ℝ) ≤ exp s)
    (hm : 0 < m) (hn : (U.card : ℝ) ≤ m) :
    powerSum q (rows w) * (renyi q (cols w) - renyi q (rows w) - s) +
        penalty q r * lowWeight w s r ≤ 2 * powerSum q (rows w) +
      x * (highWeight w U s * exp ((1-q)*(-log (highWeight w U s) + log m))) :=
  (h.positive_above hq' hr s).trans (h.positive_below hq hq' hs hx U hc hd hm hn)

end EntropyIncidence
