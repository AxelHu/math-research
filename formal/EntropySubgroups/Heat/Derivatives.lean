import EntropySubgroups.Heat.Mixture

/-!
# Spatial derivatives and the heat equation

Logarithmic time runs towards smaller noise. The time derivative is
therefore the negative spatial second derivative multiplied by the
noise variance. We prove this first on the line and then on the circle,
using the local bounds for all differentiated series.
-/

noncomputable section

open Real Finset Set

namespace EntropySubgroups.Heat

namespace Series

theorem line_space (t x : ℝ) : HasDerivAt (line t) (exp t * first t x) x := by
  have hz := (hasDerivAt_id' x).const_mul (exp t)
  have h := (((hz.fun_pow 2).neg.div_const 2).exp).const_mul (exp t * (√(2 * π))⁻¹)
  have he : line t = fun y => exp t * (√(2 * π))⁻¹ * exp (-(exp t * y)^2 / 2) :=
    funext (line_eq t)
  rw [he]
  convert h using 1
  simp only [first, line_eq, Pi.neg_apply]
  ring

theorem first_space (t x : ℝ) : HasDerivAt (first t) (exp t * second t x) x := by
  have hz := ((hasDerivAt_id' x).const_mul (exp t)).neg
  convert (line_space t x).mul hz using 1
  simp only [first, second, Pi.neg_apply]
  ring

theorem line_time (t x : ℝ) :
    HasDerivAt (fun s => line s x) (-second t x) t := by
  have hz := (Real.hasDerivAt_exp t).mul_const x
  have h := ((Real.hasDerivAt_exp t).mul_const (√(2 * π))⁻¹).mul
    (((hz.fun_pow 2).neg.div_const 2).exp)
  simp only [second, line_eq]
  convert h using 1
  simp only [Pi.neg_apply]
  ring

variable {A B : ℝ → ℝ → ℝ}

theorem wrap_space (ha : Controlled A) (hb : Controlled B)
    (hd : ∀ t x, HasDerivAt (A t) (exp t * B t x) x) (t x : ℝ) :
    HasDerivAt (fun y => ∑' n : ℤ, A t (y + n))
      (exp t * ∑' n : ℤ, B t (x + n)) x := by
  obtain ⟨R, ht, hx⟩ := box t x
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℤ => fun y => A t (y + n))
    (g' := fun n : ℤ => fun y => exp t * B t (y + n))
    ((envelope_summable R).mul_left (exp t)) isOpen_Ioo isPreconnected_Ioo
    ?_ ?_ hx (ha.summable t x) hx
  · intro n y _
    have h := (hd t (y + n)).comp y ((hasDerivAt_id' y).add_const (n : ℝ))
    simpa only [Function.comp_def, mul_one] using h
  · intro n y hy
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb.le_envelope ht hy n) (exp_pos t).le

theorem wrap_time (ha : Controlled A) (hb : Controlled B)
    (hd : ∀ t x, HasDerivAt (fun s => A s x) (-B t x) t) (t x : ℝ) :
    HasDerivAt (fun s => ∑' n : ℤ, A s (x + n)) (-(∑' n : ℤ, B t (x + n))) t := by
  obtain ⟨R, ht, hx⟩ := box t x
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℤ => fun s => A s (x + n))
    (g' := fun n : ℤ => fun s => -B s (x + n))
    (envelope_summable R) isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hd s (x + n)) ?_ ht (ha.summable t x) ht
  intro n s hs
  rw [norm_neg]
  exact hb.le_envelope hs hx n

end Series

open Series

theorem k_space (t x : ℝ) : HasDerivAt (k t) (exp t * k₁ t x) x :=
  wrap_space line_controlled first_controlled line_space t x

theorem k₁_space (t x : ℝ) : HasDerivAt (k₁ t) (exp t * k₂ t x) x :=
  wrap_space first_controlled second_controlled first_space t x

theorem k_time (t x : ℝ) : HasDerivAt (fun s => k s x) (-k₂ t x) t :=
  wrap_time line_controlled second_controlled line_time t x

variable {Ω : Type*} [Fintype Ω] (w Y : Ω → ℝ)

private theorem mixture_space {A B : ℝ → ℝ → ℝ}
    (hd : ∀ t x, HasDerivAt (A t) (exp t * B t x) x) (t x : ℝ) :
    HasDerivAt (fun y => ∑ i, w i * A t (y - Y i))
      (exp t * ∑ i, w i * B t (x - Y i)) x := by
  rw [mul_sum]
  refine HasDerivAt.fun_sum (u := univ) fun i _ => ?_
  have h := ((hd t (x - Y i)).comp x ((hasDerivAt_id' x).sub_const (Y i))).const_mul (w i)
  simpa only [Function.comp_def, mul_one, mul_left_comm (w i) (exp t)] using h

theorem p_space (t x : ℝ) : HasDerivAt (p w Y t) (exp t * p₁ w Y t x) x :=
  mixture_space w Y (A := k) (B := k₁) k_space t x

theorem p₁_space (t x : ℝ) : HasDerivAt (p₁ w Y t) (exp t * p₂ w Y t x) x :=
  mixture_space w Y (A := k₁) (B := k₂) k₁_space t x

theorem p_time (t x : ℝ) : HasDerivAt (fun s => p w Y s x) (-p₂ w Y t x) t := by
  unfold p p₂
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := univ) fun i _ => ?_
  simpa only [mul_neg] using (k_time t (x - Y i)).const_mul (w i)

theorem p_second_space (t x : ℝ) :
    HasDerivAt (deriv (p w Y t)) (exp t ^ 2 * p₂ w Y t x) x := by
  have he : deriv (p w Y t) = fun y => exp t * p₁ w Y t y :=
    funext fun y => (p_space w Y t y).deriv
  rw [he, sq, mul_assoc]
  exact (p₁_space w Y t x).const_mul (exp t)

theorem p_heat (t x : ℝ) :
    deriv (fun s => p w Y s x) t = -(exp (-t)^2) * deriv (deriv (p w Y t)) x := by
  rw [(p_time w Y t x).deriv, (p_second_space w Y t x).deriv, neg_mul, ← mul_assoc,
    ← mul_pow, ← exp_add, neg_add_cancel, exp_zero, one_pow, one_mul]

theorem c_eq_deriv (t x : ℝ) :
    c w Y t x = exp (-t) * deriv (p w Y t) x / p w Y t x := by
  rw [c, (p_space w Y t x).deriv, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

end EntropySubgroups.Heat
