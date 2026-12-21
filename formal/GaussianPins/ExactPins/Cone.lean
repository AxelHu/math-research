import GaussianPins.ExactPins.Criterion

/-! A central majority forces nonvanishing on the inverse-base orbit.
No arithmetic condition on the number of digits is used. -/
noncomputable section
namespace ExactPins
open MeasureTheory Measure GaussianPins Complex Finset Filter Topology Metric

lemma wave_half {t : ℝ} (ht : |t|≤1/6) : 1/2≤(wave t).re := by
  rw [wave,Real.fourierChar_apply,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Real.exp_zero,one_mul]
  rw [←Real.cos_pi_div_three,←Real.cos_abs (2*Real.pi*(-t))]
  have hp := Real.pi_pos
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0≤2*Real.pi)).trans_eq (by ring)

lemma center_half {b d : ℂ} (hb : 1<‖b‖) (hd : ‖d‖≤‖b‖/6) (j : ℕ) :
    1/2 ≤ (wave (b⁻¹^(j+1)*d).re).re := by
  apply wave_half
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine hd.trans ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (le_self_pow₀ hb.le (Nat.succ_ne_zero _)) (by norm_num)

lemma majority {m n : ℕ} (a : Fin (m+n) → ℂ)
    (h : 2*m<n) (hn : ∀ i, ‖a i‖=1) (he : ∀ i : Fin n, 1/2≤(a (Fin.natAdd m i)).re) :
    (∑ i, a i)≠0 := by
  have h₁ : -(m:ℝ)≤∑ i : Fin m, (a (Fin.castAdd n i)).re := by
    have g (i : Fin m) : -1≤(a (Fin.castAdd n i)).re :=
      (abs_le.mp ((abs_re_le_norm _).trans_eq (hn _))).1
    simpa using sum_le_sum (s:=univ) (fun i _ => g i)
  have h₂ : (n:ℝ)*(1/2)≤∑ i : Fin n, (a (Fin.natAdd m i)).re := by
    simpa using sum_le_sum (s:=univ) (fun i _ => he i)
  have hh : 2*(m:ℝ)<n := by exact_mod_cast h
  intro hz
  have hr := congrArg Complex.re hz
  rw [Complex.re_sum,Fin.sum_univ_add,Complex.zero_re] at hr
  linarith

end ExactPins
