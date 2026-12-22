import EntropySubgroups.Loss.Translate
import EntropySubgroups.Section.Bridge

/-!
# Reference entropy after reduction

The row cost is the gap in the conditional log-sum inequality.
Average it against the other Gaussian. The two orientations use the
same reference entropy for the sum.
-/

noncomputable section
open Real Finset
namespace EntropySubgroups.Loss
open Theta Residue Section

variable (p : ℕ) [NeZero p] {s t r : ℝ}

def reference (s t r : ℝ) :=
  ∑ a, conv (mass p s) (mass p t) a * (-log (mass p r a))

theorem reference_eq (s t r : ℝ) :
    reference p s t r = ∑ a, mass p s a * cross p t r a := by
  rw [reference, conv_test]
  simp only [cross, mul_sum, mul_assoc]

theorem reference_comm (s t r : ℝ) :
    reference p s t r = reference p t s r := by
  rw [reference, reference, conv_test, conv_test, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm, mul_comm _ (mass _ s _)]

theorem sum_le_reference (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    Hsum (mass p s) (mass p t) ≤ reference p s t r := by
  let P := conv (mass p s) (mass p t)
  have hp := (mass_isLaw p hs).conv (mass_isLaw p ht)
  have hg (a : ZMod p) :
      P a - mass p r a ≤ P a * (-log (mass p r a)) - P a * (-log (P a)) := by
    rcases (hp.1 a).eq_or_lt with he | he
    · change 0 = P a at he
      simp [← he, (mass_pos p hr a).le]
    · linarith only [gibbs_term (show 0 < P a from he) (mass_pos p hr a)]
  have h := sum_le_sum (s := univ) (fun a _ => hg a)
  rw [sum_sub_distrib, sum_sub_distrib, show ∑ a, P a = 1 from hp.2,
    (mass_isLaw p hr).2, sub_self, sub_nonneg] at h
  exact h

def average (s t r : ℝ) :=
  cost t r + moment s / (2*r^2) - cost t t + h p t - reference p s t r

theorem row_average (hs : 0 < s) (t r : ℝ) :
    HasSum (fun x => law s x * rowLoss p t r x) (average p s t r) := by
  have ha := ((law_hasSum hs).mul_right (cost t r)).add
    ((law_second_summable hs).hasSum.div_const (2*r^2))
  have hb := (ha.sub ((law_hasSum hs).mul_right (cost t t))).add
    ((law_hasSum hs).mul_right (h p t))
  have hh := hb.sub (test_sum p hs (cross p t r))
  rw [average, reference_eq]
  simp only [one_mul] at hh
  convert hh using 1
  ext x
  unfold rowLoss
  ring

theorem average_nonneg (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    0 ≤ average p s t r := by
  rw [← (row_average p hs t r).tsum_eq]
  exact tsum_nonneg (fun x => mul_nonneg (law_pos hs x).le (rowLoss_nonneg p ht hr x))

theorem average_bound (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hr' : r^2 ≤ 2*s^2) :
    exp (-((1+(p:ℝ)/s)^2)) / 8 ≤ average p s t r :=
  wrap_cost p hs ht hr hr' (row_average p hs t r)

end EntropySubgroups.Loss
