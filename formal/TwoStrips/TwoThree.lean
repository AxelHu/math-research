import TwoStrips.Energy

/-!
# Direct consequence for multiplication by two and three
-/

open Real

namespace TwoStrips.OrbitLaw
noncomputable section

variable {P Q d e b : ℕ} {Ω : Type} [Fintype Ω]

def powers (μ : OrbitLaw P Q d Ω) (i j : ℕ) : OrbitLaw (P^i) (Q^j) d Ω where
  point := μ.point
  mass := μ.mass
  nonneg := μ.nonneg
  total := μ.total
  order := μ.order
  invP := fun f hf => by simpa only [mean, Nat.cast_pow] using μ.mean_P hf i
  invQ := fun f hf => by simpa only [mean, Nat.cast_pow] using μ.mean_Q hf j

theorem two_three_energy (μ : OrbitLaw 2 3 (e*b) Ω)
    (hd : 2 ≤ e*b) (he : Supported e 5) (hb : b.Coprime 5) :
    1 / (4000000000000*log (2*(b : ℝ))) ≤ μ.energy := by
  by_cases h : e*b ∣ 5
  · have h₅ : e*b = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left
      (by omega)
    have hb₀ : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < e*b)
    have ht := log_two_mul hb₀
    have h₁ := μ.trivial_lower hd
    have hcast : ((e*b : ℕ) : ℝ) = 5 := by exact_mod_cast h₅
    rw [hcast] at h₁
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right ht μ.energy_nonneg]
  · let ν : OrbitLaw 4 (2*4+1) (e*b) Ω := μ.powers 2 2
    exact ν.critical_energy (by omega) he hb h

end
end TwoStrips.OrbitLaw
