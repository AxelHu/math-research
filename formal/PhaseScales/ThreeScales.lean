import PhaseScales.SevenOrders
import PhaseScales.PrimeProgression

/-!
# Three scales for the pair of cubic phases

The first theorem gives explicit constants simultaneously for both
descriptions of the complex scale. The progression theorem separates
the scales for arbitrarily large allowed primes.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {ψ : AddChar (ZMod p) ℂ}

theorem logarithmic_split (hp : p % 8 = 1) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    Nat.log 2 (splitPrime p) + 1 ≤ 288 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 76 * Nat.log 2 (splitPrime p) := by
  obtain ⟨hc₁,hc₂,_,_⟩ := logarithmic_orders (allowed_large hp) ht hψ
  obtain ⟨h₁,h₂⟩ := splitPrime_bounds hp
  have hlo : normRadius p ≤ splitPrime p := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h₁
  have hhi : splitPrime p < 2 ^ (2 * (Nat.log 2 (normRadius p) + 1) + 1) := by
    apply h₂.trans_lt
    rw [pow_succ 2, Nat.mul_comm 2 (_+1), pow_mul, mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two _) (by decide)) (by decide)
  have hq := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hhi
  have hq₂ := Nat.log_mono_right (b := 2) hlo
  have hq₃ : 0 < Nat.log 2 (splitPrime p) :=
    Nat.log_pos_iff.mpr ⟨(splitPrime_spec hp).1.1.two_le, by decide⟩
  omega

/-- Simultaneous, uniform bounds, including the two-sided estimates on
the complex scale from the least negative split prime. -/
theorem three_scales (hp : p % 8 = 1) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    detectionOrder (readout p) = 3 ∧
    3 ≤ complexOrder t ψ ∧ complexOrder t ψ ≤ absoluteOrder t ψ ∧
    Nat.log 2 (normRadius p) + 1 ≤ 96 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 38 * (Nat.log 2 (normRadius p) + 1) ∧
    Nat.log 2 (splitPrime p) + 1 ≤ 288 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 76 * Nat.log 2 (splitPrime p) ∧
    Nat.log 2 p + 1 ≤ 192 * absoluteOrder t ψ ∧
    absoluteOrder t ψ ≤ 11 * Nat.log 2 p := by
  obtain ⟨hk,hc,ha⟩ := order_chain (allowed_large hp) ht hψ
  obtain ⟨c,d,e,f⟩ := logarithmic_orders (allowed_large hp) ht hψ
  obtain ⟨g,h⟩ := logarithmic_split hp ht hψ
  exact ⟨hk,hc,ha,c,d,g,h,e,f⟩

/-- Both separations can be made arbitrarily large. The same prime
works for either square root and every primitive character. -/
theorem separated (B R N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ p % 8 = 1 ∧
      ∀ (t : ZMod p) (ψ : AddChar (ZMod p) ℂ), t ^ 2 = 2 → ψ.IsPrimitive →
        B < complexOrder t ψ ∧ R * complexOrder t ψ < absoluteOrder t ψ := by
  obtain ⟨H,hH⟩ := primes_with_radius (40 ^ (16*B))
  obtain ⟨p,hp,hpn,h₈,hlo,hhi⟩ := hH (max N (40 ^ (32 * (R * signedBound H))))
  refine ⟨p,hp,(max_lt_iff.mp hpn).1,h₈,fun t ψ ht hψ => ?_⟩
  obtain ⟨hc₁,hc₂⟩ := complex_bounds (allowed_large h₈) ht hψ
  have ha := (absolute_bounds (allowed_large h₈) ht hψ).1
  constructor
  · by_contra! h
    exact hlo.not_ge (hc₁.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 16 h)))
  · by_contra! h
    have hc : complexOrder t ψ ≤ signedBound H := hc₂.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.succ_le_succ hhi))) _)
    have h' := h.trans (Nat.mul_le_mul_left R hc)
    exact (max_lt_iff.mp hpn).2.not_ge (ha.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 h')))

end PhaseScales.Seven
