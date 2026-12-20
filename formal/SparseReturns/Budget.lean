import SparseReturns.Products
import SparseReturns.Rounding

/-!
# A common difference step with prescribed logarithmic denominator

For any proportion to be removed and any positive difference order,
the total step cost is at most the old log denominator divided by
the order. Rounding loses at most the order times the log core.
-/

open Finset Real

namespace SparseReturns
noncomputable section

variable {t T : ℝ} {d g h : ℕ}

theorem StepData.budget (s : StepData d g) (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h) :
    ∃ r : ℕ, 0 < r ∧ h*log r ≤ log d ∧
      |log (smaller d g h r) - (1-t)*log d| ≤ (h:ℝ)*log (core d g) := by
  let w := fun p => boost t (d.factorization p) ((core d g).factorization p) h
  let r := assemble d w
  have hr : 0 < r := assemble_pos _ _
  have hl : ∀ p ∈ d.primeFactors, 0 ≤ log p := fun _ hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  refine ⟨r,hr,?_,?_⟩
  · rw [log_assembled, ← log_prime_sum s.pos s.pos (dvd_refl d), Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (boost_charge ht ht' hh _ _) (hl p hp)
  · rw [← log_prime_sum s.pos (smaller_pos s.pos g h r) (smaller_dvd d g h r),
      ← log_prime_sum s.pos s.pos (dvd_refl d),
      ← log_prime_sum s.pos s.core_pos (core_dvd d g),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [s.remaining hp hr, show r.factorization p = w p from assembled_factor w hp,
      ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (hl p hp), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (boost_error ht ht' hh (s.charge hp) _) (hl p hp)

theorem StepData.reduce (s : StepData d g)
    (hT : 0 < T) (hd : T/4 ≤ log d)
    (hF : log (core d g) ≤ T^2/(2000*log d)) :
    ∃ h r : ℕ, 0 < h ∧ 0 < r ∧ ((h:ℝ)+1)*T ≤ 16*log d ∧
      (h:ℝ)*log (core d g) ≤ T/100 ∧ log r ≤ T/8 ∧
      T/10 ≤ log (smaller d g h r) ∧ log (smaller d g h r) ≤ T/6 := by
  have hd' : 0 < log d := by linarith
  let h := ⌈8*log d/T⌉₊
  have hlo : 8*log d ≤ (h:ℝ)*T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
  have hhi : (h:ℝ)*T ≤ 12*log d := by
    have he : (h:ℝ) < 8*log d/T+1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (lt_div_iff₀ hT).mp (show (h:ℝ)-1 < 8*log d/T by linarith)
    linarith
  have hp : 0 < h := Nat.ceil_pos.mpr (by positivity)
  have hF' : (h:ℝ)*log (core d g) ≤ T/100 := by
    have hh := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg h)
    rw [← mul_div_assoc] at hh
    refine hh.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hhi hT.le]
  let t := 1-T/(8*log d)
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have ht' : t ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨r,hr,hs,hb⟩ := s.budget ht ht' hp
  have he : (1-t)*log d = T/8 := by
    unfold t
    field_simp
    ring
  rw [he, abs_le] at hb
  refine ⟨h,r,hp,hr,by linarith,hF',?_,by linarith,by linarith⟩
  exact le_of_mul_le_mul_left (show (h:ℝ)*log r ≤ (h:ℝ)*(T/8) by linarith)
    (Nat.cast_pos.mpr hp)

end
end SparseReturns
