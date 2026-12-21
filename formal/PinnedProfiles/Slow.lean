import PinnedProfiles.Binary

/-! The logarithmic block schedule makes every fixed power of L subpolynomial in n. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real Filter

def microTime (B : ℝ) (l : ℕ) : ℕ := ⌈B * log ((l:ℝ)+2) / log 2⌉₊

theorem shifted_nat :
    Tendsto (fun l : ℕ => (l:ℝ)+2) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  exact fun l => le_add_of_nonneg_right (by norm_num)

theorem micro_large {B : ℝ} (hb : 0 < B) (M : ℝ) :
    ∀ᶠ l : ℕ in atTop, M ≤ (microTime B l : ℝ) := by
  have hf := ((tendsto_log_atTop.comp shifted_nat).const_mul_atTop hb).atTop_div_const
    (show 0 < log 2 by exact log_pos (by norm_num))
  exact (hf.eventually (eventually_ge_atTop M)).mono fun _ h => h.trans (Nat.le_ceil _)

theorem micro_small {B : ℝ} (hb : 0 < B) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ l : ℕ in atTop, (microTime B l : ℝ) ≤ x*l := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let t := x * log 2 / (4*B)
  have ht : 0 < t := by unfold t; positivity
  have hsmall := shifted_nat.eventually (Real.isLittleO_log_id_atTop.bound ht)
  have hs : ∀ᶠ l : ℕ in atTop, (2:ℝ)/x ≤ l :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hsmall,hs,eventually_ge_atTop 2] with l h hl h₂
  have hp : 0 ≤ log ((l:ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) l])
  have hq : 0 ≤ (l:ℝ)+2 := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hp, id_eq, abs_of_nonneg hq] at h
  have hh : (2:ℝ) ≤ l := by exact_mod_cast h₂
  have h3 : log ((l:ℝ)+2) ≤ t * (2*l) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  unfold t at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  have h4 : B * log ((l:ℝ)+2) / log 2 ≤ x*l/2 := by
    rw [div_le_iff₀ hlog]
    linarith only [h3]
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ B * log ((l:ℝ)+2) / log 2 by positivity)
  unfold microTime
  linarith only [h4,h5,(div_le_iff₀ hx).mp hl]

theorem slow_power (c : ℕ) {B C x : ℝ} (hb : 0 < B) (hc : 0 < C) (hx : 0 < x) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, 2^l ≤ n →
      two (C * width c (microTime B l)) ≤ (n:ℝ)^x := by
  have hp : 0 < C * ((c:ℝ)+5) := by positivity
  filter_upwards [micro_small hb (show 0 < x/(C*((c:ℝ)+5)) by positivity)] with l hl
  intro n hn
  have h1 : C * width c (microTime B l) ≤ (l:ℝ)*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hl
    unfold width
    push_cast
    linarith only [hl]
  refine (two_mono h1).trans ?_
  rw [two_mul,two_nat]
  exact rpow_le_rpow (by positivity) (by exact_mod_cast hn) hx.le

end PinnedProfiles
