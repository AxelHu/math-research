import PeakCoeff.Digits.Downward

/-! The only positive integer maximizers are powers of the base. -/

noncomputable section
namespace PeakDigits.Law
open MeasureTheory PeakFlat.ActualFourierLaw Filter Topology

variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem primitive {k : ℕ} (hk : ¬s ∣ k)
    (h : ‖fourier ν 1‖ ≤ ‖fourier ν (k:ℝ)‖) : k=1 := by
  have hs := H.pos
  have hsn : 0<s := Nat.zero_lt_of_lt (by have := H.base; omega : 1<s)
  let u := fun n : ℕ => ‖fourier ν ((k:ℝ)/(s:ℝ)^n)‖
  let v := fun n : ℕ => ‖fourier ν (1/(s:ℝ)^n)‖
  let a := fun n : ℕ => ‖mask p ((k:ℝ)/(s:ℝ)^(n+1))‖
  let b := fun n : ℕ => ‖mask p (1/(s:ℝ)^(n+1))‖
  have hab (n : ℕ) : a n≤b n := by
    apply mask_compare H.positive H.less
    rw [residual_small (H.inverse_small n),abs_of_pos (by positivity : 0<1/(s:ℝ)^(n+1))]
    exact residual_lower hsn hk n
  have hlim : Tendsto (fun n => u n-v n) atTop (𝓝 0) := by
    simpa only [sub_self] using (H.scaled_one k).sub (H.scaled_one 1)
  have he : ∀ n, u n=v n := backward_equality (fun _ => norm_nonneg _) H.inverse_mask hab
    (fun _ => mask_le_one H.positive H.less _) (H.scale k) (H.scale 1) hlim
    (by simpa only [u,v,pow_zero,div_one] using h)
  have he' (n : ℕ) : a n = b n := by
    have hu : u n = a n * u (n+1) := H.scale k n
    have hv : v n = b n * v (n+1) := H.scale 1 n
    rw [he n,he (n+1),hv] at hu
    exact mul_right_cancel₀ (H.inverse_pos (n+1)).ne' hu.symm
  have hkpos : 0<k := Nat.pos_of_ne_zero (by rintro rfl; exact hk (dvd_zero _))
  by_contra hne
  have hl : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  obtain ⟨n,hn⟩ := (((H.scaled_zero k).abs.comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (show |(0:ℝ)|<1/2 by norm_num)).exists
  apply (ne_of_lt (show a n < b n from ?_)) (he' n)
  apply mask_strict H.positive H.less
  change |(k:ℝ)/(s:ℝ)^(n+1)| < 1/2 at hn
  rw [residual_small (H.inverse_small n), residual_small hn,
    abs_of_pos (by positivity : 0<1/(s:ℝ)^(n+1)),
    abs_of_pos (by positivity : 0<(k:ℝ)/(s:ℝ)^(n+1))]
  exact div_lt_div_of_pos_right hl (by positivity)

theorem integer_maximizers {k : ℕ} (hk : k≠0) :
    ‖fourier ν 1‖ ≤ ‖fourier ν (k:ℝ)‖ ↔ ∃ m : ℕ, k=s^m := by
  constructor
  · intro h
    obtain ⟨m,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk s (by have := H.base; omega)
    push_cast at h
    have hstep : fourier ν ((s:ℝ)^m*(u:ℝ))=fourier ν (u:ℝ) := by
      simpa only [Int.cast_natCast] using H.integer_orbit u m
    rw [hstep] at h
    exact ⟨m,by rw [H.primitive hu h,mul_one]⟩
  · rintro ⟨m,rfl⟩
    rw [Nat.cast_pow,H.at_powers]

end PeakDigits.Law
