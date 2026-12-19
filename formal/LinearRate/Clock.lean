import LinearRate.Scalar

/-! The scale in the reciprocal bound may be taken from the current
potential. The product formulation also handles a zero initial value. -/

noncomputable section

namespace LinearRate

def clock (g : ℝ) : ℝ := 3 * Real.sqrt 2 / (2*g)

theorem clock_ge {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) : 2 ≤ clock g := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h : 4 ≤ 3 * Real.sqrt 2 := by nlinarith only [hs, Real.sqrt_nonneg 2]
  exact (le_div_iff₀ (by positivity : 0 < 2*g)).mpr (by linarith only [hg', h])

theorem clock_pos {g : ℝ} (hg : 0 < g) : 0 < clock g := by unfold clock; positivity

theorem clock_sq {g : ℝ} : clock g ^ 2 = 9 / (2*g^2) := by
  rw [clock, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem clock_scale {g : ℝ} (hg : 0 < g) : clock g * g * Real.sqrt 2 = 3 := by
  unfold clock
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem clock_tangent {g v w A : ℝ} (hg : 0 < g)
    (h : ∀ t : ℝ, 0 ≤ t → g * (t*v - A*(t^3/6)) ≤ v - w)
    (t : ℝ) (ht : 0 ≤ t) :
    3 * (t*v - A*(t^3/3)) ≤ clock g * (v - w) := by
  have hb := mul_le_mul_of_nonneg_left (h (Real.sqrt 2 * t) (by positivity)) (clock_pos hg).le
  have he : (Real.sqrt 2 * t)^3 = 2 * Real.sqrt 2 * t^3 := by
    rw [mul_pow, pow_succ (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [he] at hb
  refine le_trans (le_of_eq ?_) hb
  conv_lhs => lhs; rw [← clock_scale hg]
  ring

theorem scaled_reciprocal {K : ℝ} {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hm : ∀ n, x (n+1) ≤ x n)
    (hs : ∀ n, x n ^ 2 ≤ K * (x n - x (n+1))) (n : ℕ)
    (hK : 0 < K) :
    (K + (n:ℝ)*x 0) * x n ≤ K*x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases (hx n).eq_or_lt with hz | h
    · have hh : x (n+1) = 0 := le_antisymm ((hm n).trans_eq hz.symm) (hx _)
      rw [hh, mul_zero]
      exact mul_nonneg hK.le (hx 0)
    rw [Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_right _ h
    have hu := mul_le_mul_of_nonneg_right ih (hx (n+1))
    have hv := mul_le_mul_of_nonneg_right (hs n) (hx 0)
    have hw := mul_le_mul_of_nonneg_left (hm n) (mul_nonneg (hx n) (hx 0))
    linarith only [hu, hv, hw]

theorem current_quadratic {A K : ℝ} {v : ℕ → ℝ} (hA : 0 < A) (hK : 0 < K)
    (hv : ∀ n, 0 ≤ v n)
    (hk : ∀ n (t : ℝ), 0 ≤ t → 3 * (t * v n - A * (t^3 / 3)) ≤ K * (v n - v (n+1)))
    (n : ℕ) :
    v n * (K + (n:ℝ) * root A (v 0)) ^ 2 ≤ K ^ 2 * v 0 := by
  let x := fun i => root A (v i)
  have hx (i : ℕ) : 0 ≤ x i := root_nonneg _ _
  have hs (i : ℕ) := root_step hA hK (hv i) (hv (i+1)) (hk i)
  have hb := scaled_reciprocal hx (fun i => (hs i).1) (fun i => (hs i).2) n hK
  have hp := pow_le_pow_left₀ (mul_nonneg (add_nonneg hK.le (mul_nonneg
    (Nat.cast_nonneg _) (hx 0))) (hx n)) hb 2
  have he (i : ℕ) : A * x i ^ 2 = v i := root_value hA (hv i)
  rw [mul_pow, mul_pow K] at hp
  have hh := mul_le_mul_of_nonneg_left hp hA.le
  change v n * (K + (n:ℝ) * x 0)^2 ≤ K^2 * v 0
  rw [← he n, ← he 0]
  linarith only [hh]

end LinearRate
