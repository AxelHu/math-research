import PNWave

/-! # Exact gaps and the distribution of the tail -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

-- The convolution and unchanged are reused from EMBands in the
-- companion work on singular mass, with a smaller import list.
def convolution (f z : ℤ → ℂ) (Q : ℤ) (I : Finset ℤ) (k : ℤ) :=
  ∑ l ∈ I, f (k-l*Q)*z l

/-- There is no spill of Fourier mass, even if the envelope has a jump. -/
theorem unchanged (f z : ℤ → ℂ) (Q D L k : ℤ) (I : Finset ℤ)
    (hQ : 0 ≤ Q) (hf : ∀ j, D < |j| → f j = 0) (hz : z 0 = 1)
    (h0 : 0 ∈ I) (hI : ∀ l ∈ I, |l| ≤ L)
    (hk : |k| < Q-D ∨ L*Q+D < |k|) :
    convolution f z Q I k = f k := by
  unfold convolution
  rw [sum_eq_single_of_mem 0 h0]
  · simp [hz]
  · intro l hl hn
    suffices h : D < |k-l*Q| by rw [hf _ h,zero_mul]
    by_contra! hd
    have hd' := abs_le.mp hd
    have h₁ := mul_le_mul_of_nonneg_right (hI l hl) hQ
    have h₂ := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ |l| by have := abs_pos.mpr hn; omega) hQ
    rw [← abs_of_nonneg hQ] at h₁ h₂
    rw [← abs_mul,abs_of_nonneg hQ] at h₁
    rw [← abs_mul,one_mul,abs_of_nonneg hQ] at h₂
    rcases hk with h|h
    · have := abs_lt.mp h
      rw [le_abs] at h₂
      omega
    · have := abs_le.mp h₁
      rw [lt_abs] at h
      omega

/-- The coefficients at multiples of Q read the new law exactly.
We extend the array on I by zero outside I. -/
theorem read_tail (f z : ℤ → ℂ) (Q D k : ℤ) (I : Finset ℤ)
    (hd : 0 ≤ D) (hQ : D < Q)
    (hf : ∀ j, D < |j| → f j = 0) (hf0 : f 0 = 1)
    (hz : ∀ j, j ∉ I → z j = 0) :
    convolution f z Q I (k*Q) = z k := by
  have zero (j : ℤ) (hj : j ≠ k) : f (k*Q-j*Q) * z j = 0 := by
    have su : 1 ≤ |k-j| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hj))
    have h : D < |k*Q-j*Q| := by
      rw [← sub_mul,abs_mul,abs_of_pos (hd.trans_lt hQ)]
      exact hQ.trans_le (le_mul_of_one_le_left (hd.trans hQ.le) su)
    rw [hf _ h,zero_mul]
  unfold convolution
  by_cases hk : k ∈ I
  · rw [sum_eq_single_of_mem k hk (fun j _ h => zero j h),sub_self,hf0,one_mul]
  · rw [sum_eq_zero (fun j hj => zero j (fun eq => hk (eq ▸ hj))),hz _ hk]

end Normality
