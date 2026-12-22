import CutOverlaps.GroupGainDouble

/-! A fixed power of two suffices, uniformly in the precision and
in all alphabets. The proof uses only monotonicity, nonnegativity at
one group and the affine doubling inequality. -/

noncomputable section
open MeasureTheory Filter
namespace CutOverlaps.GroupGain

theorem iterate {L δ c : ℝ} (hL : 0 ≤ L) (hd : 0 < δ) (hc : 0 < c)
    (large : 2 ≤ c*δ*L) {k : ℕ} (many : 4*(1+c) ≤ k*(c*δ))
    {h : ℕ → ℝ} (nn : 0 ≤ h 1) (mono : Monotone h)
    (step : ∀ n, 0 < n → c*((1-δ)*L-h n) ≤ 2*(1+c)*(h (n+n)-h n)+1) :
    (1-2*δ)*L ≤ h (2^k) := by
  by_contra! low
  have grow (i : ℕ) (hi : i < k) :
      c*δ*L ≤ 4*(1+c)*(h (2^(i+1)) - h (2^i)) := by
    have t := (mono (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)).trans low.le
    have s := step (2^i) (by positivity)
    rw [pow_succ,Nat.mul_two]
    linarith only [s,large,mul_le_mul_of_nonneg_left t hc.le]
  have total (i : ℕ) (hi : i ≤ k) : (i:ℝ)*(c*δ*L) ≤ 4*(1+c)*h (2^i) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul,pow_zero]
      exact mul_nonneg (by positivity) nn
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hi),grow i hi]
  have above : L ≤ h (2^k) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(1+c) by positivity)
    linarith only [mul_le_mul_of_nonneg_right many hL,total k le_rfl]
  linarith only [above,low,mul_nonneg hd.le hL]

theorem schedule {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ k : ℕ, 4*(1+c) ≤ k*(c*δ) ∧
      ∀ᶠ L : ℕ in atTop, 2 ≤ c*δ*L ∧ loss (2^k) ≤ δ*L := by
  obtain ⟨k,hk⟩ := exists_nat_ge (4*(1+c)/(c*δ))
  refine ⟨k,(div_le_iff₀ (by positivity)).mp hk,?_⟩
  have a := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/(c*δ)))
  have b := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (loss (2^k)/δ))
  filter_upwards [a,b] with L ha hb
  exact ⟨(div_le_iff₀' (by positivity)).mp ha,(div_le_iff₀' hd).mp hb⟩

end CutOverlaps.GroupGain
