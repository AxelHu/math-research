import CutOverlaps.PacketGainLongFees

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain.LongRow
open Components Phase Localization

variable {k l n v V N j : ℕ} {x y w ζ s p A C T : ℝ}
    {I : Type*} [Fintype I] [Nonempty I] {D : Charts s}

variable {W L R : ℕ} {M : ℝ}

structure Saturated (D : Charts s) (t p M : ℝ) (v k V N : ℕ) (x ζ : ℝ) : Prop where
  two : 2 ≤ ζ*x
  small : period v ≤ s/2
  time : (V:ℝ)+N ≤ Scale.resolution (ζ*x)
  read : 3+p+M+t+N ≤ Scale.resolution (ζ*x)
  fee : 4+p+t ≤ Scale.resolution (ζ*x)
  tag : (2:ℝ)^D.steps*4*(5+v) ≤ Scale.resolution (ζ*x)
  coarse : 2+t+V+N+k ≤ Scale.resolution x

theorem roll (D : Charts s) (pos : 0 < W) (p M T : ℝ) (L R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → ∀ x ζ : ℝ, 2 ≤ ζ*x → ζ*x ≤ x →
      (n:ℝ)*n ≤ Scale.resolution (ζ*x) →
      Saturated D (T*n) (p*n) M (W*n) k (R*n) (L*n) x ζ := by
  filter_upwards [small_period D.pos pos,linear 0 (R+L),linear (3+M) (p+T+L),
    linear 4 (p+T),linear ((2:ℝ)^D.steps*4*5) ((2:ℝ)^D.steps*4*W),
    linear 2 (T+R+L+1)] with n tiny order read fee tag coarse
  intro k hk x ζ two late limit
  refine ⟨two,tiny,le_trans ?_ (order.trans limit),le_trans ?_ (read.trans limit),
    le_trans ?_ (fee.trans limit),le_trans ?_ (tag.trans limit),
    le_trans ?_ (coarse.trans (limit.trans (Scale.resolution_mono late)))⟩
  all_goals push_cast; linarith only [show (k:ℝ) ≤ n by exact_mod_cast hk]

theorem large_power (hz : 0 < ζ) :
    ∀ᶠ x : ℝ in atTop, x^8 ≤ Scale.resolution (ζ*x) := by
  have pos := mul_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hz
  have small := (isLittleO_pow_exp_pos_mul_atTop 8 pos).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_gt_atTop 0,small] with x hx h
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.le 8),one_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_assoc] at h
  rw [Scale.resolution,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact h

theorem rows_bound (large : 2 ≤ n) (hn : n ≤ x) :
    x ≤ (↑(n*⌈x^2⌉₊:ℕ):ℝ) ∧ (↑(n*⌈x^2⌉₊:ℕ):ℝ) ≤ x^4 := by
  have hx : 2 ≤ x := (show (2:ℝ) ≤ n by exact_mod_cast large).trans hn
  have h₀ : 0 ≤ x := by linarith only [hx]
  constructor
  · have a := Nat.le_ceil (x^2)
    have b : ⌈x^2⌉₊ ≤ n*⌈x^2⌉₊ := Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by nlinarith only [hx,a]) (Nat.cast_le.mpr b)
  rw [Nat.cast_mul,show x^4=x*x^3 by ring]
  refine mul_le_mul hn ?_ (Nat.cast_nonneg _) h₀
  have sq : 4 ≤ x^2 := by nlinarith only [hx]
  linarith only [Nat.ceil_lt_add_one (sq_nonneg x),sq,
    mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

end DistinctPressure.PacketGain.LongRow
