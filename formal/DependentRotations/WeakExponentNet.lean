import DependentRotations.WeakTolerance

/-!
# Exact logarithmic exponent for the length of the corrected net
-/

noncomputable section
namespace DependentRotations.Mixing

def netExponent (q : ℕ) : ℝ := Real.log (4*(q:ℝ)+1) / Real.log (3/2)

theorem netExponent_nonneg (q : ℕ) : 0 ≤ netExponent q := by
  unfold netExponent
  exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q]))
    (Real.log_nonneg (by norm_num))

theorem netExponent_pow (q n : ℕ) :
    (((4*q+1)^n : ℕ) : ℝ) = ((3/2:ℝ)^n) ^ netExponent q := by
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have he : (3/2:ℝ) ^ netExponent q = 4*(q:ℝ)+1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/2)]
    unfold netExponent
    rw [mul_div_cancel₀ _ hlog.ne', Real.exp_log (by positivity)]
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3/2), mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/2), he]
  norm_cast

theorem first_geometric_crossing {t : ℝ} (ht : 1 ≤ t) :
    ∃ n : ℕ, t < (3/2:ℝ)^n ∧ (3/2:ℝ)^n ≤ 3/2*t := by
  classical
  have h := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 3/2)
  have hn := Nat.find_spec h
  refine ⟨Nat.find h, hn, ?_⟩
  have hp : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro he
    rw [he,pow_zero] at hn
    exact ht.not_gt hn)
  have hm : (3/2:ℝ) ^ (Nat.find h - 1) ≤ t :=
    not_lt.mp (Nat.find_min h (by omega : Nat.find h - 1 < Nat.find h))
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3/2))
  rw [← pow_succ',Nat.sub_add_cancel hp]

theorem netCost {L B x : ℝ} (q m : ℕ) (hL : 0 ≤ L) (hB : 0 < B)
    (hx : 0 < x) (hl : 1/B ≤ Real.log x) :
    ∃ n : ℕ, netTolerance L n ≤ x^(-B) ∧
      (((4*q+1)^n*m : ℕ) : ℝ) ≤
        ((3/2*B) ^ netExponent q * m) * (Real.log x) ^ netExponent q := by
  have ht : 1 ≤ B*Real.log x := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp hl
  obtain ⟨n,hs,hu⟩ := first_geometric_crossing ht
  refine ⟨n,netTolerance_target hL hx hs.le,?_⟩
  rw [Nat.cast_mul,netExponent_pow]
  have hp : 0 ≤ Real.log x := (by positivity : 0 ≤ 1/B).trans hl
  have hb := Real.rpow_le_rpow (by positivity) hu (netExponent_nonneg q)
  apply (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)).trans
  rw [← mul_assoc,Real.mul_rpow (by positivity : (0:ℝ) ≤ 3/2*B) hp]
  exact le_of_eq (by ring)

end DependentRotations.Mixing
