import CutOverlaps.HistoryFieldInteger

/-! A bounded common denominator leaves a single archimedean
test. One nonarchimedean restriction clears one further prime. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools
namespace Denominator

theorem lattice {m : ℕ} (pm : 0 < m) {T : Set ℂ}
    (clear : ∀ y ∈ T, ∃ z : ℤ, (m:ℂ)*y = z) : Places.Narrow T := by
  refine .cut (NormedField.toAbsoluteValue ℂ) (Or.inr ⟨RingHom.id _,fun _ => rfl⟩) ?_
  intro R
  apply Places.Narrow.finite
  let b := ⌈(m:ℝ)*R⌉
  apply (((Set.finite_Icc (-b) b).image (fun z : ℤ => (z:ℂ)/(m:ℂ))).subset)
  rintro y ⟨hy,high⟩
  obtain ⟨z,eq⟩ := clear y hy
  have cap : |(z:ℝ)| ≤ (b:ℝ) := by
    rw [←Complex.norm_intCast,←eq,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg m)).trans (Int.le_ceil _)
  have mem : z ∈ Icc (-b) b := by
    obtain ⟨l,h⟩ := abs_le.mp cap
    exact ⟨by exact_mod_cast l,by exact_mod_cast h⟩
  exact ⟨z,mem,(div_eq_iff (Nat.cast_ne_zero.mpr pm.ne' : (m:ℂ) ≠ 0)).mpr (eq.symm.trans (mul_comm _ _))⟩

theorem amplify (p : ℕ) (hp : p.Prime) (v : AbsoluteValue ℂ ℝ)
    (eq : ∀ x : ℚ, v (algebraMap ℚ ℂ x) = padicNorm p x) (R : ℝ) :
    ∃ k : ℕ, ∀ x : ℚ, v (algebraMap ℚ ℂ x) ≤ R →
      padicNorm p ((p^k:ℕ) * x) ≤ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  have val : v (p:ℂ) = (p:ℝ)⁻¹ := by
    simpa only [map_natCast,padicNorm.padicNorm_p_of_prime,Rat.cast_inv,Rat.cast_natCast]
      using eq (p:ℚ)
  have pos : 0 < (p:ℝ)^k := pow_pos (Nat.cast_pos.mpr hp.pos) _
  refine ⟨k,fun x bound => ?_⟩
  have high : v (algebraMap ℚ ℂ ((p^k:ℕ) * x)) ≤ 1 := by
    rw [map_mul,map_mul,map_natCast,Nat.cast_pow,map_pow,val,inv_pow,inv_mul_le_iff₀ pos,mul_one]
    exact bound.trans hk.le
  rw [eq] at high
  exact_mod_cast high

end Denominator
end CutOverlaps.PlaceSelect.FieldTools
