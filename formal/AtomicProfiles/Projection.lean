import AtomicProfiles.Frequencies

/-! A discrete Fourier decomposition of a twisted periodic sequence. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {m : ℕ} {ω z : ℂ}

def projection (m : ℕ) (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  (m:ℂ)⁻¹ * ∑ r ∈ range m, (z⁻¹)^r * f r

lemma projection_shift (f : ℕ → ℂ) (hz : z ≠ 0) (hf : f m = z^m * f 0) :
    projection m (fun r => f (r+1)) z = z * projection m f z := by
  let a := fun r : ℕ => (z⁻¹)^r * f r
  have hs : ∑ r ∈ range m, a (r+1) = ∑ r ∈ range m, a r := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub]
    simp only [a, pow_zero, one_mul, hf, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hz), inv_one, sub_self]
  unfold projection
  rw [mul_left_comm z]
  congr 1
  change _ = z * ∑ r ∈ range m, a r
  rw [← hs, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold a
  rw [pow_succ', ← mul_assoc z, ← mul_assoc z, mul_inv_cancel₀ hz, one_mul]

lemma projection_sum (hm : 0 < m) (F : Frequencies m ω) (f : ℕ → ℂ) :
    ∑ z ∈ F.freq, projection m f z = f 0 := by
  unfold projection
  rw [← mul_sum, sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp only [pow_zero, one_mul, sum_const, F.size, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)]
  · intro i hi hn
    rw [← sum_mul, F.cancel i (Nat.pos_of_ne_zero hn) (mem_range.mp hi), zero_mul]

end AtomicProfiles
