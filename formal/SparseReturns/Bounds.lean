import SparseReturns.Budget
import SparseReturns.Precision

/-! # Fitting the projected grid and all its representatives into the same square -/

namespace SparseReturns
noncomputable section

open Real

variable {T : ℝ} {d g h m r j : ℕ}

theorem StepData.core_large (s : StepData d g) (hd : 0 < log d) :
    1/2 ≤ log (core d g) := by
  have hd' : (1:ℝ) < d := (Real.log_pos_iff (by positivity : (0:ℝ) ≤ d)).mp hd
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd
    (show d ≠ 1 by intro he; simp [he] at hd')
  have hpc : p ∣ core d g := Nat.dvd_gcd hpd (s.hits _ (Nat.mem_primeFactors.mpr
    ⟨hp,hpd,s.pos.ne'⟩))
  have h₂ : (2:ℝ) ≤ core d g := by
    exact_mod_cast hp.two_le.trans (Nat.le_of_dvd s.core_pos hpc)
  exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
    (Real.log_le_log (by norm_num) h₂)

theorem bounds_order (hp : 0 < h) (hc : 1/2 ≤ log g)
    (hF : (h:ℝ)*log g ≤ T/100) :
    (h:ℝ) ≤ T/50 ∧ log g ≤ T/100 := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast hp
  constructor
  · nlinarith
  · nlinarith

theorem bound_reps (hT : 100 ≤ T)
    (hF : log g ≤ T/100) (hg : 0 < g)
    (hm : T/10 ≤ log m) (hm' : 0 < m) :
    g * count T ≤ m := by
  have hr : (g:ℝ) ≤ exp (T/100) := (Real.log_le_iff_le_exp (by positivity)).mp hF
  have hm'' : exp (T/10) ≤ (m:ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mp hm
  have ht := mul_le_mul hr (count_small hT) (by positivity) (by positivity)
  rw [← Real.exp_add] at ht
  have hu := (ht.trans (Real.exp_le_exp.mpr (show T/100+T/12 ≤ T/10 by linarith))).trans hm''
  exact_mod_cast hu

theorem bound_index
    (hF : log g ≤ T/100) (hj : j ≤ g^2) :
    (j:ℝ) ≤ exp (T/50) := by
  have h₁ : (g:ℝ) ≤ exp (T/100) := by
    by_cases hg : g = 0
    · simp [hg, (Real.exp_pos _).le]
    exact (Real.log_le_iff_le_exp (by positivity)).mp hF
  have h₂ : (j:ℝ) ≤ (g:ℝ)^2 := by exact_mod_cast hj
  have h₃ : exp (T/100)^2 = exp (T/50) := by rw [sq, ← exp_add]; ring_nf
  exact (h₂.trans (pow_le_pow_left₀ (by positivity) h₁ 2)).trans_eq h₃

theorem bound_rep_square (hT : 100 ≤ T) (hj : (j:ℝ) ≤ exp (T/50)) :
    count T * j < side T := by
  have ht := mul_le_mul (count_small hT) hj (by positivity) (by positivity)
  rw [← exp_add] at ht
  have hu := (ht.trans (exp_le_exp.mpr (show T/12+T/50 ≤ T/2 by linarith))).trans_lt
    (side_big hT)
  exact_mod_cast hu

theorem bound_step_square (hT : 100 ≤ T) (hj : (j:ℝ) ≤ exp (T/50))
    (hr : 0 < r) (hs : log r ≤ T/8) (hh : (h:ℝ) ≤ T/50) :
    h * (r*j) < side T := by
  have hr' : (r:ℝ) ≤ exp (T/8) := (Real.log_le_iff_le_exp (by positivity)).mp hs
  have hh' : (h:ℝ) ≤ exp (T/4) := hh.trans
    (le_trans (by linarith : T/50 ≤ T/4+1) (add_one_le_exp _))
  have ht := mul_le_mul hh' (mul_le_mul hr' hj (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [← exp_add, ← exp_add] at ht
  have hu := (ht.trans (exp_le_exp.mpr (show T/4+(T/8+T/50) ≤ T/2 by linarith))).trans_lt
    (side_big hT)
  exact_mod_cast hu

end
end SparseReturns
