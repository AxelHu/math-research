import EntropySubgroups.Core.Law

/-!
# Absolute fluctuations of information

At each fixed shift x, compare p(y) with q(x+y), where q is the law of
the independent sum. The positive part of the reverse log ratio costs
at most the total mass of q. The forward signed average is the doubling
increment. Symmetry then controls deviations from the original entropy.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss

namespace EntropySubgroups.Core

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Mean absolute change in information under a given shift. -/
def row (p q : G → ℝ) (x : G) : ℝ :=
  ∑ y, p y * |log (p y) - log (q (x+y))|

theorem row_nonneg {p : G → ℝ} (q : G → ℝ) (hp : ∀ y, 0 ≤ p y) (x : G) :
    0 ≤ row p q x :=
  sum_nonneg fun y _ => mul_nonneg (hp y) (abs_nonneg _)

private theorem log_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    a * |log a - log b| ≤ a * (log a - log b) + 2 * b := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul, zero_add]
    positivity
  have hq := hab hp
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h'
  rcases le_total 0 (log a - log b) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
    linarith
  · rw [abs_of_nonpos hnonpos]
    linarith

private theorem row_cost (p q : G → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hpos : ∀ x y, 0 < p x → 0 < p y → 0 < q (x+y)) (x : G) :
    p x * row p q x ≤
      p x * ((∑ y, p y * (-log (q (x+y)))) - ∑ y, p y * (-log (p y))) + 2 * p x := by
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  have h := sum_le_sum (s := univ) (fun y _ => log_cost (hp y) (hq (x+y)) (hpos x y hx))
  have hsum : ∑ y, q (x+y) = 1 := Equiv.sum_comp (Equiv.addLeft x) q |>.trans hq1
  rw [sum_add_distrib, ← mul_sum, hsum, mul_one] at h
  have hdiff (y) : p y * (log (p y) - log (q (x+y))) =
      p y * (-log (q (x+y))) - p y * (-log (p y)) := by ring
  simp_rw [hdiff, sum_sub_distrib] at h
  rw [mul_comm 2, ← mul_add]
  exact mul_le_mul_of_nonneg_left h hx.le

theorem mean_row {Ω : Type*} [Fintype Ω] [DecidableEq G]
    (w : Ω → ℝ) (Y : Ω → G) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    ∑ x, law w Y x * row (law w Y) (pairLaw w Y) x ≤ doubling w Y + 2 := by
  have h := sum_le_sum (s := univ) (fun x _ =>
    row_cost (law w Y) (pairLaw w Y) (law_nonneg w Y hw)
      (pairLaw_nonneg w Y hw) (pairLaw_total w Y hs)
      (fun _ _ => pairLaw_pos w Y hw) x)
  refine h.trans_eq ?_
  simp_rw [mul_sub, sum_add_distrib, sum_sub_distrib, law_entropy]
  rw [← sum_mul, ← mul_sum, law_total w Y hs, one_mul, mul_one,
    sum_pair_function w Y (fun z => -log (pairLaw w Y z))]
  have hq (a : Ω × Ω) : pairLaw w Y (Y a.1 + Y a.2) =
      discreteAtom (fun b : Ω × Ω => w b.1 * w b.2) (fun b => Y b.1 + Y b.2) a :=
    law_at_label _ _ a
  simp only [hq, doubling, gain, discreteEntropy]

/-- Compare two independent information densities through the same sum. -/
theorem mean_centered (p q : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {H : ℝ} (hH : ∑ x, p x * (-log (p x)) = H) :
    ∑ x, p x * |-log (p x) - H| ≤ 2 * ∑ x, p x * row p q x := by
  let g (x y : G) := |log (p y) - log (q (x+y))|
  have hpoint (x y : G) :
      |-log (p x) - -log (p y)| ≤ g x y + g y x := by
    rw [show -log (p x) - -log (p y) = log (p y) - log (p x) by ring]
    unfold g
    rw [add_comm y x, abs_sub_comm (log (p x)) (log (q (x+y)))]
    exact abs_sub_le _ _ _
  have hmean (x : G) :
      |-log (p x) - H| ≤ ∑ y, p y * (g x y + g y x) := by
    have hdiff : -log (p x) - H = ∑ y, p y * (-log (p x) - -log (p y)) := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← sum_mul, hp1, one_mul, hH]
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp y)]
    exact mul_le_mul_of_nonneg_left (hpoint x y) (hp y)
  have hswap : ∑ x, p x * (∑ y, p y * g y x) = ∑ x, p x * row p q x := by
    unfold row
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
  have h := sum_le_sum (s := univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hmean x) (hp x))
  refine h.trans_eq ?_
  simp only [mul_add, sum_add_distrib]
  rw [hswap, two_mul]
  rfl

end EntropySubgroups.Core
