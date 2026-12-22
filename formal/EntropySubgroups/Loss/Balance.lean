import EntropySubgroups.Loss.Average
import EntropySubgroups.Profile.Binary
import EntropySubgroups.Theta.Gap

/-!
# Cancelling the second moments

Use the squared scales as weights. The exact reference entropy identity
separates the two theta losses from the two losses of a lift.
-/

noncomputable section

open Real
namespace EntropySubgroups.Loss
open Theta Residue Section Profile

variable (p : ℕ) [NeZero p] {s t r a b : ℝ}

private theorem component (hs : 0 < s) (hr : 0 < r) (ha : a = s^2/r^2) (t : ℝ) :
    a * (h p s - log a / 2) =
      a * (average p t s r + reference p t s r + (log (theta s) - log (theta r))) +
      moment s / (2*r^2) - a * ((moment s + moment t) / (2*r^2)) := by
  have hm : a * (moment s / (2*s^2)) = moment s / (2*r^2) := by
    rw [ha]
    field_simp
  have hl : log a = 2*log s - 2*log r := by
    rw [ha, log_div (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  rw [average, cost, cost, hl, theta, theta, log_div (partition_pos hs).ne' hs.ne',
    log_div (partition_pos hr).ne' hr.ne']
  simp only [add_div]
  linarith only [hm]

theorem balance (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (ha : a = s^2/r^2) (hb : b = t^2/r^2) (hab : a+b=1) :
    reference p s t r +
      a * (average p t s r + (log (theta s)-log (theta r))) +
      b * (average p s t r + (log (theta t)-log (theta r))) =
      blend (h p s) (h p t) a b := by
  have h₁ := component p hs hr ha t
  rw [reference_comm p t] at h₁
  have h₂ := component p ht hr hb s
  rw [blend, h₁, h₂]
  have hu := congrArg (fun x => x * (reference p s t r - (moment s + moment t) / (2*r^2))) hab
  simp only [add_div] at hu ⊢
  linarith only [hu]

theorem reserve (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (ha : a = s^2/r^2) (hb : b = t^2/r^2) (hab : a+b=1) (htr : t ≤ r) :
    Hsum (mass p s) (mass p t) + a * (log (theta s)-log (theta r)) +
      b * average p s t r ≤ blend (h p s) (h p t) a b := by
  rw [← balance p hs ht hr ha hb hab]
  have ha' : 0 ≤ a := ha.symm ▸ (by positivity : 0 ≤ s^2/r^2)
  have hb' : 0 ≤ b := hb.symm ▸ (by positivity : 0 ≤ t^2/r^2)
  have htheta := log_le_log (theta_pos hr) (theta_antitone ht htr)
  linarith only [sum_le_reference p hs ht hr, mul_nonneg ha' (average_nonneg p ht hs hr),
    mul_nonneg hb' (sub_nonneg.mpr htheta)]

theorem two_reserves (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s)
    (hr : 0 < r) (he : r^2 = s^2+t^2) (ha : a = s^2/r^2) (hb : b = t^2/r^2)
    {c C : ℝ} (hc : 0 < c)
    (htheta : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ √2 * u →
      c * exp (-C*u^2) * (1-u^2/v^2) ≤ log (theta u) - log (theta v)) :
    Hsum (mass p s) (mass p t) + b * (c * exp (-C*s^2) / 2 +
      exp (-((1+(p:ℝ)/s)^2)) / 8) ≤ blend (h p s) (h p t) a b := by
  have hr' : r^2 ≤ 2*s^2 := by linarith only [he, pow_le_pow_left₀ ht.le hts 2]
  have hsr : s ≤ r := by nlinarith only [he, hr, sq_nonneg t]
  have hu : r ≤ √2 * s := by
    have he' : (√2*s)^2 = 2*s^2 := by rw [mul_pow, sq_sqrt (by norm_num)]
    nlinarith only [he', hr', show 0 < √2*s by positivity]
  have hab : a+b=1 := by
    rw [ha, hb, ← add_div, ← he, div_self (by positivity)]
  have ha' : 1/2 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity)]
    linarith only [hr']
  have hb' : 0 ≤ b := by rw [hb]; positivity
  refine le_trans ?_ (reserve p hs ht hr ha hb hab (hts.trans hsr))
  have hgap := htheta s r hs hsr hu
  rw [show 1-s^2/r^2 = b by linarith only [hab,ha]] at hgap
  have hθ := mul_le_mul ha' hgap (mul_nonneg (by positivity) hb') (by linarith only [ha'])
  linarith only [hθ, mul_le_mul_of_nonneg_left (average_bound p hs ht hr hr') hb']

end EntropySubgroups.Loss
