import PinnedProfiles.Twelfth

/-! Numerical properties that hold throughout one complete dyadic frequency block. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


open Real Filter

theorem width_ge (c m : ℕ) : m ≤ width c m :=
  (one_mul m).symm.le.trans (Nat.mul_le_mul_right m (by omega))

theorem width_small {P : ℝ} {c m n : ℕ} (hp : 1 ≤ P)
    (hs : two (P*width c m) ≤ scale n) : (width c m : ℝ) ≤ scale n :=
  (le_add_of_nonneg_right zero_le_one).trans ((two_nat_bound (width c m)).trans
    ((two_mono (le_mul_of_one_le_left (Nat.cast_nonneg _) hp)).trans hs))

structure Block (n D₀ c m J : ℕ) (ζ d κ P : ℝ) : Prop where
  window : Window n D₀ c m J
  depth : (D₀:ℝ) ≤ ζ*n
  scaleOne : 1 ≤ scale n
  space : d+3 ≤ ζ * scale n
  logStart : log (2/ζ) ≤ scale n
  logEnd : 3 ≤ log 2 * ζ * scale n
  coarse : max 1 (max d κ) ≤ ζ*m
  slow : two (P*width c m) ≤ scale n

def rootDepth (ζ : ℝ) (l : ℕ) := ⌊ζ*((2^l:ℕ):ℝ)⌋₊

theorem blocks_eventual {B ζ P d : ℝ} (κ : ℝ) (c : ℕ)
    (hB : 0 < B) (hz : 0 < ζ) (hz' : ζ ≤ 1) (hd : 0 ≤ d) (hp : 1 ≤ P) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, 2^l ≤ n →
      Block n (rootDepth ζ l) c (microTime B l)
        ((n-rootDepth ζ l)/width c (microTime B l)) ζ d κ P := by
  have hs := slow_power c hB (zero_lt_one.trans_le hp) (by norm_num : (0:ℝ) < 1/12)
  have ht := micro_large hB (max 1 (max d κ) / ζ)
  have hl : 0 < log 2 * ζ := mul_pos (log_pos (by norm_num)) hz
  filter_upwards [hs, ht, scale_large 1, scale_large ((d+3)/ζ),
    scale_large (log (2/ζ)), scale_large (3/(log 2*ζ))] with l h hco h₀ h₁ h₂ h₃
  intro n hn
  let N := (2^l:ℕ)
  let m := microTime B l
  have he : scale N ≤ scale n := scale_mono hn
  have hbb : max 1 (max d κ) ≤ ζ*m := by
    rw [mul_comm]
    exact (div_le_iff₀ hz).mp hco
  have hm : 0 < m := by
    by_contra! hm
    have hh : (m:ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hm
    rw [hh,mul_zero] at hbb
    linarith [(le_max_left (1:ℝ) (max d κ)).trans hbb]
  have hscale : d+3 ≤ ζ*scale N := by rw [mul_comm]; exact (div_le_iff₀ hz).mp h₁
  have h₄ : (m:ℝ) ≤ scale N :=
    (show (m:ℝ) ≤ width c m by exact_mod_cast width_ge c m).trans
      (width_small hp (h N le_rfl))
  have h₅ := scale_absorb h₀ hz hscale
  have hD : rootDepth ζ l ≤ N := by
    have hle : (rootDepth ζ l : ℝ) ≤ ζ*N :=
      Nat.floor_le (mul_nonneg hz.le (Nat.cast_nonneg N))
    exact_mod_cast hle.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hz')
  have hD' : 2*m < rootDepth ζ l := by
    have hh : (3*m:ℕ) ≤ rootDepth ζ l := by
      apply Nat.le_floor
      rw [Nat.cast_mul,Nat.cast_ofNat]
      change 3*(m:ℝ) ≤ ζ*N
      linarith [mul_nonneg hd (zero_le_one.trans h₀)]
    omega
  refine ⟨⟨hm,hD',hD.trans hn,rfl⟩,?_,h₀.trans he,
    hscale.trans (mul_le_mul_of_nonneg_left he hz.le),h₂.trans he,?_,hbb,h n hn⟩
  · have hle : (rootDepth ζ l : ℝ) ≤ ζ*N :=
      Nat.floor_le (mul_nonneg hz.le (Nat.cast_nonneg N))
    exact hle.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hz.le)
  · rw [mul_comm]
    exact (div_le_iff₀ hl).mp (h₃.trans he)

end PinnedProfiles
