import CutOverlaps.PhaseMass

/-! The two scale gaps dominate any exponential-in-the-word
distortion for lengths at most C N, including the factor 8k in
the safety radius. -/

noncomputable section
open Filter
namespace CutOverlaps.Phase
open Grid

theorem square_le {N : ℕ} (large : 4 ≤ N) : N*N ≤ 2^N := by
  induction N, large using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem gap {k n u d : ℕ} (eq : k = 2^n) (slack : d + k + 3 + n ≤ u) :
    (2:ℝ)^d * period u ≤ radius k := by
  have kp : 0 < k := by rw [eq]; positivity
  have b : (2:ℝ)^(d+k+3+n) ≤ 2^u := pow_le_pow_right₀ (by norm_num) slack
  have h : (k:ℝ) = 2^n := by exact_mod_cast eq
  rw [radius,le_div_iff₀ (by positivity : (0:ℝ) < 8*k),period,period,
    Components.tolerance_nat,Components.tolerance_nat,one_div,inv_pow,inv_pow]
  rw [pow_add,pow_add,pow_add] at b
  rw [h]
  field_simp
  linarith only [b]

theorem gap_linear {N c D i : ℕ}
    (large : 8 * (D*(c+1)+9) ≤ N) (len : i ≤ c*N) :
    D*(i+1) + 3 + 6*N ≤ low N := by
  have big : 6 ≤ N := by omega
  have a : (2:ℕ)^N = low N * 8 := by
    rw [low_power big]
    calc
      _ = 2^(N-3+3) := by rw [Nat.sub_add_cancel (by omega : 3 ≤ N)]
      _ = _ := by rw [pow_add]; norm_num
  have b : i+1 ≤ (c+1)*N := by rw [Nat.add_mul]; omega
  have r := Nat.mul_le_mul_left D b
  have t := Nat.mul_le_mul_right N large
  have sq := square_le (by omega : 4 ≤ N)
  nlinarith only [r,t,sq,big,a]

theorem mid_double {N : ℕ} (big : 6 ≤ N) : mid N = 2 * low N := by
  have h : (2:ℕ)^N = (2 * 2^(N-3))*4 := by
    calc
      _ = 2^(N-3+3) := by rw [Nat.sub_add_cancel (by omega : 3 ≤ N)]
      _ = _ := by rw [pow_add]; ring
  rw [low_power big,mid,h,Nat.mul_div_cancel _ (by decide : 0 < 4)]

theorem low_le_fine (N : ℕ) : low N ≤ fine N :=
  (Nat.div_le_self _ _).trans (le_self_pow₀
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide))

theorem high_double {N : ℕ} (big : 6 ≤ N) : 2 * fine N ≤ highLevel N := by
  have h : (2:ℕ) ≤ 2^N := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ N))
  rw [highLevel,fine,show (7:ℕ) = 6+1 by rfl,pow_succ,mul_comm 2]
  exact Nat.mul_le_mul_left _ h

theorem gaps (C : ℝ) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, (i:ℝ) ≤ C*N →
      (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N) ∧
      (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N) := by
  obtain ⟨c,hc⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop (8 * (D*(c+1)+9))] with N large
  intro i len
  have big : 6 ≤ N := by omega
  have h : i ≤ c*N := by
    exact_mod_cast len.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  have t := gap_linear large h
  constructor
  · apply gap (low_power big)
    rw [mid_double big]
    omega
  apply gap (fine_power N)
  have z := high_double big
  have u := low_le_fine N
  omega

end CutOverlaps.Phase
