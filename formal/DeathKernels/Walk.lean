import DeathKernels.Commutant

/-! Stochastic roots within the commutant, for any order. -/

noncomputable section
namespace DeathKernels

/-- Powers formed using the countable matrix product. -/
def walk (K : Kernel) : ℕ → Kernel
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => ∑' k, K i k * walk K n k j

theorem walk_one (K : Kernel) : walk K 1 = K := by
  funext i j
  simp only [walk, mul_ite, mul_one, mul_zero, tsum_ite_eq]

theorem walk_two (K : Kernel) (i j : ℕ) :
    walk K 2 i j = ∑' k, K i k * K k j := by
  rw [walk, walk_one]

namespace Rates

variable (R : Rates)

theorem walk_newton (a : ℕ → ℝ) (r : ℕ) :
    walk (R.newton a) r = R.newton (a^r) := by
  induction r with
  | zero =>
    have h : a^(0 : ℕ) = R.multiplier 0 := by
      funext i
      simp [multiplier]
    rw [h]
    funext i j
    exact (R.initial i j).symm
  | succ r ih =>
    rw [pow_succ', ← R.newton_mul]
    funext i j
    rw [walk, ih]
    exact (R.newton_lower a).tsum_mul _ _ _

theorem commuting_root {t : ℝ} (ht : 0 < t) (S : Kernel)
    (a : ℕ → ℝ) (r : ℕ) :
    (Stochastic S ∧ CommutesViaSums (R.transition t) S ∧ walk S r = R.newton a) ↔
      ∃ b : ℕ → ℝ, b 0 = 1 ∧ R.CompletelyMonotone b ∧ b^r = a ∧ S = R.newton b := by
  constructor
  · rintro ⟨hs,hcomm,hr⟩
    obtain ⟨b,h0,hb,rfl⟩ := (R.positive_time ht S).mp ⟨hs,hcomm⟩
    have hd := congrArg diag hr
    rw [walk_newton, newton_diag, newton_diag] at hd
    exact ⟨b,h0,hb,hd,rfl⟩
  · rintro ⟨b,h0,hb,rfl,rfl⟩
    exact ⟨(R.newton_stochastic_iff _).mpr ⟨h0,hb⟩, R.newton_commutes b t,
      R.walk_newton b r⟩

end Rates
end DeathKernels
