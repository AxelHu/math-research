import PeakCoeff.Digits.DigitLaw

/-! Comparison down the digit scales. The discrepancy of two decreasing
products propagates towards zero without a loss. This avoids taking
logarithms of masks which can vanish. -/

noncomputable section
namespace PeakDigits
open MeasureTheory PeakFlat.ActualFourierLaw Filter Topology

theorem propagate {u v a b : ℝ}
    (hu : 0≤u) (hb : 0<b) (hab : a≤b) (hb1 : b≤1)
    (h : 0≤a*u-b*v) : a*u-b*v ≤ u-v := by
  have hd : a*u-b*v ≤ b*(u-v) := by
    rw [mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hab hu) le_rfl
  have hv : 0≤u-v := nonneg_of_mul_nonneg_right (h.trans hd) hb
  exact hd.trans (mul_le_of_le_one_left hv hb1)

theorem backward_equality {u v a b : ℕ → ℝ}
    (hu : ∀ n,0≤u n) (hb : ∀ n,0<b n) (hab : ∀ n,a n≤b n) (hb1 : ∀ n,b n≤1)
    (hs : ∀ n, u n = a n * u (n+1)) (ht : ∀ n, v n = b n * v (n+1))
    (hlim : Tendsto (fun n => u n-v n) atTop (𝓝 0))
    (h0 : v 0≤u 0) : ∀ n,u n=v n := by
  have hstep (n : ℕ) (h : 0≤u n-v n) : u n-v n ≤ u (n+1)-v (n+1) := by
    rw [hs n,ht n] at h ⊢
    exact propagate (hu _) (hb n) (hab n) (hb1 n) h
  have hn (n : ℕ) : 0≤u n-v n := by
    induction n with
    | zero => exact sub_nonneg.mpr h0
    | succ n ih => exact ih.trans (hstep n ih)
  have hm := monotone_nat_of_le_succ (f:=fun n => u n-v n) (fun n => hstep n (hn n))
  intro n
  exact sub_eq_zero.mp (le_antisymm (hm.ge_of_tendsto hlim n) (hn n))

theorem residual_lower {s k : ℕ} (hs : 0<s) (hk : ¬s ∣ k) (n : ℕ) :
    1/(s:ℝ)^(n+1) ≤ residual (k/(s:ℝ)^(n+1)) := by
  let u := round (k/(s:ℝ)^(n+1))
  have hn : (k:ℤ)-u*(s:ℤ)^(n+1) ≠ 0 := by
    intro h
    apply hk
    apply Int.natCast_dvd_natCast.mp
    rw [sub_eq_zero.mp h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) _
  have hl : (1:ℝ)≤|(k:ℝ)-(u:ℝ)*(s:ℝ)^(n+1)| := by exact_mod_cast Int.one_le_abs hn
  change _ ≤ |(k:ℝ)/(s:ℝ)^(n+1)-(u:ℝ)|
  have hpos : 0<(s:ℝ)^(n+1) := by positivity
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, mul_comm ((s:ℝ)^(n+1)) (u:ℝ)]
  exact div_le_div_of_nonneg_right hl hpos.le

namespace Law
variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} (H : Law s p ν)
include H

theorem inverse_small (n : ℕ) : |1/(s:ℝ)^(n+1)|<1/2 := by
  have hs : (2:ℝ)<(s:ℝ)^(n+1) :=
    calc
      (2:ℝ)<3 := by norm_num
      _ ≤ (s:ℝ) := H.base_real
      _ ≤ (s:ℝ)^(n+1) := by
        simpa using pow_le_pow_right₀ H.large.le (Nat.succ_le_succ (Nat.zero_le n))
  rw [abs_of_pos (by have := H.pos; positivity : 0<1/(s:ℝ)^(n+1))]
  exact one_div_lt_one_div_of_lt (by norm_num) hs

theorem inverse_mask (n : ℕ) : 0 < ‖mask p (1/(s:ℝ)^(n+1))‖ :=
  mask_pos H.positive H.less (H.inverse_small n)

variable [IsProbabilityMeasure ν]

theorem scale (x : ℝ) (n : ℕ) :
    ‖fourier ν (x/(s:ℝ)^n)‖ =
      ‖mask p (x/(s:ℝ)^(n+1))‖ * ‖fourier ν (x/(s:ℝ)^(n+1))‖ := by
  rw [H.down (x/(s:ℝ)^n), div_div, ←pow_succ, norm_mul]

theorem inverse_pos (m : ℕ) : 0<‖fourier ν (1/(s:ℝ)^m)‖ := by
  obtain ⟨n,hn,hm⟩ := (((H.scaled_one 1).eventually_const_lt zero_lt_one).and
    (eventually_ge_atTop m)).exists
  induction hm using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k _ ih =>
    rw [H.scale 1 k]
    exact mul_pos (H.inverse_mask k) ih

theorem height_pos : 0<‖fourier ν 1‖ := by simpa using H.inverse_pos 0

end Law
end PeakDigits
