import LocalPollard.DilateBase

/-! The sliding-window lower bound survives extension and dilation. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {T : ℝ → ℝ} {r h a : ℝ}

private theorem padRight_before {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 2) :
    (∫ x in u..v, padRight T x) = ∫ x in u..v, T x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le huv]
  exact fun {x} hx => if_pos (hx.2.trans hv)

private theorem padRight_tail {v : ℝ} (hv : 2 ≤ v) :
    (∫ x in (2 : ℝ)..v, padRight T x) = v-2 := by
  calc
    _ = ∫ _x in (2 : ℝ)..v, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hv]
      exact ae_of_all _ fun x hx => if_neg (not_le.mpr hx.1)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- For a window crossing the right end, compare to the final full window.
The omitted portion has density at most one, exactly the padding density. -/
theorem padRight_window (hr : Profile T) (hh : 0 < h) (hh1 : h ≤ 1)
    (ht : Tested T h a) {u : ℝ} (hu : 0 ≤ u) :
    a*h ≤ block (padRight T) u h := by
  by_cases huv : u+h ≤ 2
  · rw [block, padRight_before (le_add_of_nonneg_right hh.le) huv]
    exact ht u hu huv
  have hv := (not_le.mp huv).le
  have hb := ht (2-h) (by linarith) (by linarith)
  rw [block, sub_add_cancel] at hb
  have hf := padRight_profile hr
  have hl : 2-h ≤ u := by linarith only [hv]
  have hi := intervalIntegral.integral_mono_on hl
    (hf.ii (2-h) u) (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => hf.top x)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hf.ii (2-h) u) (hf.ii u (u+h))
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.ii (2-h) 2) (hf.ii 2 (u+h)),
      padRight_before (sub_le_self 2 hh.le) le_rfl, padRight_tail hv] at hs
  unfold block
  linarith only [hi, hs, hb]

theorem dilate_tested (hr : Profile T) (hh : 0 < h) (hh1 : h ≤ 1)
    (ht : Tested T h a) (hr0 : 0 < r) :
    Tested (dilate (padRight T) r) (h/r) a := by
  intro u hu _
  have hi := padRight_window hr hh hh1 ht (mul_nonneg hr0.le hu)
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a := u) (b := u+h/r) (padRight T) r
  rw [smul_eq_mul, mul_add, mul_div_cancel₀ _ hr0.ne'] at he
  apply le_of_mul_le_mul_left _ hr0
  change r * (a * (h/r)) ≤ r * (∫ x in u..u+h/r, padRight T (r*x))
  rw [he, mul_left_comm r a, mul_div_cancel₀ _ hr0.ne']
  exact hi

/-- Stretch to the least integer number of windows covering the input length. -/
theorem reciprocal_mesh (hh : 0 < h) :
    ∃ (n : ℕ) (r : ℝ), 1 ≤ r ∧ r < 1+h ∧ (n : ℝ)*(h/r) = 1 := by
  let n := ⌈1/h⌉₊
  have hlow : 1 ≤ (n : ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhigh := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (div_nonneg zero_le_one hh.le)) hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hhigh
  refine ⟨n, (n : ℝ)*h, hlow, hhigh, ?_⟩
  rw [← mul_div_assoc, div_self (zero_lt_one.trans_le hlow).ne']

end LocalPollard
