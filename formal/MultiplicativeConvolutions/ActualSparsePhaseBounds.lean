import MultiplicativeConvolutions.ActualClockRescaling
import MultiplicativeConvolutions.Frequency
import Mathlib.Algebra.Order.Round

/-! The nearest-integer frequencies are the genuine sparse phases:
their backward ratios are uniformly bounded across groups of bounded
length, the terminal phase is bounded, and the first integer confines
the tested frequency to an interval of fixed length. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualSparsePhaseBounds
open Set Finset
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FirstClockCut

variable {m : ℕ}

def sparsePhase (s : Fin m→ℝ) (x : ℕ→Fin m) (Δ ξ : ℝ) (j : ℕ) : ℝ :=
  (ξ*Δ)*prefixSlope s x j

def backwardsMultiplier (s : Fin m→ℝ) (x : ℕ→Fin m) (i j : ℕ) : ℝ :=
  prefixSlope s x i/prefixSlope s x j

theorem prefixSlope_ne_zero (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ i,0 < |s i|) (j : ℕ) :
    prefixSlope s x j≠0 := by
  intro H
  have hAbs := prefix_abs_slope s hs x j
  rw [H,abs_zero] at hAbs
  exact (Real.exp_pos _).ne' hAbs.symm

theorem sparsePhase_ratio (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ i,0 < |s i|)
    (Δ ξ : ℝ) (i j : ℕ) :
    sparsePhase s x Δ ξ i=backwardsMultiplier s x i j*sparsePhase s x Δ ξ j := by
  unfold sparsePhase backwardsMultiplier
  field_simp [prefixSlope_ne_zero s x hs j]

theorem sparse_backwards_ratio_bound (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ i,0 < |s i|)
    {B : ℝ} (hB : ∀ a,clockDuration s a≤B) {i j : ℕ} (hij : i≤j) :
    |backwardsMultiplier s x i j|≤Real.exp ((j-i:ℕ)*B) := by
  rw [backwardsMultiplier, abs_div,prefix_abs_slope s hs,prefix_abs_slope s hs,←Real.exp_sub,Real.exp_le_exp]
  have H := elapsed_upper_extra (clockDuration s) hB x i (j-i)
  rw [Nat.add_sub_of_le hij] at H
  linarith only [H]

theorem sparse_terminal_bound (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ i,0 < |s i|)
    {a R A ξ Δ : ℝ} (hA : ∀ j,a≤clockDuration s j) (hR : 0<R) (hAR : |ξ|≤A*R)
    {n : ℕ} (hn : Real.log R≤(n:ℝ)*a) :
    |sparsePhase s x Δ ξ n|≤A* |Δ| := by
  rw [sparsePhase,abs_mul,abs_mul,prefix_abs_slope s hs]
  have H := hn.trans (elapsed_lower (clockDuration s) hA x n)
  have hE : Real.exp (-elapsed (clockDuration s) x n)≤1/R := by
    rw [one_div,←Real.exp_log hR,←Real.exp_neg,Real.exp_le_exp]
    linarith
  calc
    _ ≤ (A*R)* |Δ| * (1/R) := mul_le_mul
      (mul_le_mul_of_nonneg_right hAR (abs_nonneg _)) hE
      (Real.exp_pos _).le (by have HH := (abs_nonneg ξ).trans hAR; positivity)
    _ = _ := by field_simp

theorem first_phase_frequency_interval (s : Fin m→ℝ) (x : ℕ→Fin m) (ξ Δ : ℝ)
    (hΔ : Δ≠0) :
    |ξ-(round (sparsePhase s x Δ ξ 0):ℝ)/Δ|≤1/(2* |Δ|) := by
  have h := abs_sub_round (ξ*Δ)
  have he : sparsePhase s x Δ ξ 0=ξ*Δ := by simp [sparsePhase,prefixSlope]
  rw [he]
  have E : ξ-(round (ξ*Δ):ℝ)/Δ=(ξ*Δ-(round (ξ*Δ):ℝ))/Δ := by field_simp
  rw [E,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hΔ)).mpr
  have H : (1/(2* |Δ|))* |Δ|=1/2 := by field_simp [abs_ne_zero.mpr hΔ]
  rwa [H]

end MultiplicativeConvolutions.ActualSparsePhaseBounds
