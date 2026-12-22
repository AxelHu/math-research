import EntropySlopes.Noise
import EntropyIncrements.RealData

/-!
# Two equal weights, varying correlation

This uses the scalar information at one time. The test at squared
correlation one half pays for the part of the score depending only
on the Gaussian. The other tests recover the noisier comparison.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {x q a b m A B e : ℝ}

def transport (q x : ℝ) := 2*q*x / (1+(2*q-1)*x)

theorem directional_test (hm : 0 < m) (hq : 0 < q)
    (ht : q*x^2*(1-m) ≤ m*(A+q^2*e)) (z : ℝ) :
    2*z*x-z^2*(x^2+q*e+A/q) ≤ m := by
  have h := mul_le_mul_of_nonneg_left ht (sq_nonneg z)
  apply le_of_mul_le_mul_left _ hq
  rw [mul_sub,← mul_assoc q (z^2) (x^2+q*e+A/q),mul_comm q (z^2),
      mul_assoc _ q, mul_add q (x^2+q*e),mul_div_cancel₀ _ hq.ne']
  apply le_of_mul_le_mul_left _ hm
  linarith only [h,mul_nonneg hq.le (sq_nonneg (m-z*x))]

theorem averaged_test (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (he : A+B ≤ x*(1-x)-e)
    (ht : q*x^2*(1-a) ≤ a*(A+q^2*e))
    (hu : q*x^2*(1-b) ≤ b*(B+q^2*e)) (z : ℝ) :
    2*z*x-z^2*(x^2+q*e+(x*(1-x)-e)/(2*q)) ≤ (a+b)/2 := by
  have h₁ := directional_test ha hq ht z
  have h₂ := directional_test hb hq hu z
  have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hq.le) (sq_nonneg z)
  rw [add_div] at h₃
  rw [show (x*(1-x)-e)/(2*q)=(x*(1-x)-e)/q/2 by ring]
  linarith only [h₁,h₂,h₃]

theorem half_test (ha : 0 < a) (hb : 0 < b)
    (he : A+B ≤ x*(1-x)-e)
    (ht : (1/2)*x^2*(1-a) ≤ a*(A+(1/2)^2*e))
    (hu : (1/2)*x^2*(1-b) ≤ b*(B+(1/2)^2*e)) :
    x + e/2 ≤ (a+b)/2 := by
  have h := averaged_test ha hb (by norm_num : (0:ℝ)<1/2) he ht hu 1
  linarith only [h]

theorem ideal_scale (hx : 0 ≤ x) (hq : q ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 2 ∧
        2*z*x-z^2*(x^2+x*(1-x)/(2*q)) = transport q x := by
  have hp : 0 < q := by linarith only [hq.1]
  have ht : 0 ≤ (2*q-1)*x := mul_nonneg (by linarith only [hq.1]) hx
  have hd : 0 < 1+(2*q-1)*x := by linarith only [ht]
  refine ⟨2*q/(1+(2*q-1)*x),by positivity,?_,?_⟩
  · rw [div_le_iff₀ hd]
    linarith only [hq.2,ht]
  unfold transport
  field_simp
  ring

theorem recover (hx : 0 ≤ x) (hq : q ∈ Set.Icc (1/2:ℝ) 1) (hp : 0 ≤ e)
    (ha : 0 < a) (hb : 0 < b) (he : A+B ≤ x*(1-x)-e)
    (ht : q*x^2*(1-a) ≤ a*(A+q^2*e))
    (hu : q*x^2*(1-b) ≤ b*(B+q^2*e)) :
    transport q x ≤ (a+b)/2 + 2*e := by
  have hq' : 0 < q := by linarith only [hq.1]
  obtain ⟨z,hz,hz',hzx⟩ := ideal_scale hx hq
  have h := averaged_test ha hb hq' he ht hu z
  have h₀ : q*e - e/(2*q) ≤ e/2 := by
    have he' := (le_div_iff₀ (by positivity : 0 < 2*q)).mpr
      (show e/2*(2*q) ≤ e by linarith only [mul_le_of_le_one_left hp hq.2])
    linarith only [he',mul_le_of_le_one_left hp hq.2]
  have hs : z^2*(q*e-e/(2*q)) ≤ 4*(e/2) :=
    (mul_le_mul_of_nonneg_left h₀ (sq_nonneg z)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hz,hz']) (by positivity))
  rw [sub_div] at h
  linarith only [h,hs,hzx]

theorem transport_step (hq : q ∈ Set.Icc (1/2:ℝ) 1)
    (hx : 0 ≤ x) (hm : x ≤ m) :
    transport q m ≤ transport q x + 2*(m-x) := by
  have hv : 0 ≤ 2*q-1 := by linarith only [hq.1]
  have hl : 1 ≤ 1+(2*q-1)*x := le_add_of_nonneg_right (mul_nonneg hv hx)
  have hr : 1 ≤ 1+(2*q-1)*m := le_add_of_nonneg_right (mul_nonneg hv (hx.trans hm))
  have hl' := zero_lt_one.trans_le hl
  have hr' := zero_lt_one.trans_le hr
  have hprod := one_le_mul_of_one_le_of_one_le hl hr
  have step : transport q m - transport q x =
      2*q*(m-x)/((1+(2*q-1)*x)*(1+(2*q-1)*m)) := by
    unfold transport
    rw [div_sub_div _ _ hr'.ne' hl'.ne',mul_comm (1+(2*q-1)*m) (1+(2*q-1)*x)]
    congr 1
    ring
  rw [← sub_le_iff_le_add',step,div_le_iff₀ (mul_pos hl' hr')]
  exact (show 2*q*(m-x) ≤ 2*(m-x) by
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hm) hq.2]).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) hprod)

end EntropySlopes.Gaussian
