import PhaseScales.SevenSigned
import PhaseScales.SevenLower
import PhaseDetection.TensorMoment

/-!
# Complex and absolute upper bounds

A short norm nonresidue makes the two complex coefficient characters
opposite. For the absolute test there is a simpler construction: the
gain 1+t on the second probe cancels the first at t, but not at -t.
This uses only two three-row blocks.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {ψ : AddChar (ZMod p) ℂ}

private theorem opposite (hp : 5 < p) (ht : t ^ 2 = 2) (a b : ℤ)
    (h : quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) = -1) :
    quadraticChar (ZMod p) (8 * factor p * ((a : ZMod p) + t * b)) ≠
      quadraticChar (ZMod p) (8 * factor p * ((a : ZMod p) + -t * b)) := by
  have hn : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by ring]
    exact pow_ne_zero _ (Ring.two_ne_zero (odd_char hp))
  have he : (8 * factor p * ((a : ZMod p) + t * b)) *
      (8 * factor p * ((a : ZMod p) + -t * b)) =
      (8 * factor p)^2 * ↑(a ^ 2 - 2 * b ^ 2 : ℤ) := by
    push_cast
    conv_rhs => rw [← ht]
    ring
  have ha := congrArg (quadraticChar (ZMod p)) he
  rw [map_mul, map_mul _ ((8 * factor p)^2), quadraticChar_sq_one' (mul_ne_zero hn (factor_ne hp)), h, one_mul] at ha
  intro heq
  rw [heq] at ha
  exact (show (-1 : ℤ) < 0 by decide).not_ge (ha ▸ mul_self_nonneg _)

/-- A complex moment witness at any height with a norm nonresidue. -/
theorem complex_witness (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive)
    (a b : ℤ) (h : quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) = -1) :
    ∃ k ≤ signedBound (max a.natAbs b.natAbs), ∃ π τ : Fin 7 → Equiv.Perm (Fin k),
      moment (readout p) (twist t) π τ ψ 1 ≠ moment (readout p) (twist (-t)) π τ ψ 1 := by
  obtain ⟨k,hk,q,P,_,he⟩ := signed_probe hp a b
  refine ⟨k,hk,P.first,P.second,?_⟩
  rw [ne_eq, P.moment_iff (odd_char hp) hψ, he, he]
  exact opposite hp ht a b h

theorem complex_upper (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    ∃ k ≤ signedBound (normRadius p), ∃ π τ : Fin 7 → Equiv.Perm (Fin k),
      moment (readout p) (twist t) π τ ψ 1 ≠ moment (readout p) (twist (-t)) π τ ψ 1 := by
  obtain ⟨a,b,he,h⟩ := normRadius_witness ht (by omega)
  rw [← he]
  exact complex_witness hp ht hψ a b h

def absoluteBound (p : ℕ) := 6 + bitCost (Nat.log 2 ((p-1)/2))

theorem absoluteBound_le (p : ℕ) :
    absoluteBound p ≤ 8 + 3 * Nat.log 2 ((p-1)/2) := by
  unfold absoluteBound bitCost
  split <;> omega

private theorem two_blocks (hp : 5 < p) (s : ZMod p) :
    ∃ k ≤ absoluteBound p,
      ∃ (q : QuadraticForm (ZMod p) (Cubic p) → ZMod p)
        (P : Probe (readout p) (Fin k) q), P.col = 2 ∧
        ∀ z, q (twist z) = factor p * ((1 + z) + (1 - z) * s ^ 2) := by
  have hodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨n,hn,hs⟩ := short_scalar hodd s
  have hw : wireCost (n : ℤ) ≤ bitCost (Nat.log 2 ((p-1)/2)) := by
    have := Nat.log_mono_right (b := 2) hn
    simp only [wireCost, Int.natAbs_natCast, bitCost]
    split <;> split <;> omega
  have h := (at_anchor hp 0 1).attach (at_anchor hp 2 3) (full hp).inj
    (((full hp).wiring (by decide)).1 2) (n : ℤ)
  obtain ⟨k,hk,P,hP⟩ := h
  refine ⟨k, hk.trans (Nat.add_le_add_left hw 6), _, P,hP,fun z => ?_⟩
  rw [first_twist, second_twist, Int.cast_natCast]
  rcases hs with hs | hs <;> rw [hs] <;> ring

/-- The gain 1+t has square (1+t)/(t-1). The first test coefficient
therefore vanishes, while the second is 4(2+t) times a nonzero factor. -/
theorem absolute_upper (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    ∃ k ≤ absoluteBound p, ∃ π τ : Fin 7 → Equiv.Perm (Fin k),
      ‖moment (readout p) (twist t) π τ ψ 1‖ ≠ ‖moment (readout p) (twist (-t)) π τ ψ 1‖ := by
  obtain ⟨k,hk,q,P,_,he⟩ := two_blocks hp (1+t)
  refine ⟨k,hk,P.first,P.second,?_⟩
  rw [ne_eq, P.norm_moment_iff (odd_char hp) hψ, he, he]
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (odd_char hp)
  have hm : (2 : ZMod p) + t ≠ 0 := by
    apply left_ne_zero_of_mul (b := 2 - t)
    rw [show (2 + t) * (2 - t) = 4 - t ^ 2 by ring, ht]
    rwa [show (4 : ZMod p) - 2 = 2 by ring]
  have hz : 1 + t + (1 - t) * (1 + t) ^ 2 = 0 := by
    rw [show 1 + t + (1 - t) * (1 + t) ^ 2 = (1+t)*(2-t^2) by ring,ht,sub_self,mul_zero]
  have hn : 1 + -t + (1 - -t) * (1 + t) ^ 2 = 2 * 2 * (2 + t) := by
    rw [show 1 + -t + (1 - -t) * (1 + t) ^ 2 =
      2 * 2 * (2+t) + (3+t) * (t^2 - 2) by ring, ht, sub_self, mul_zero, add_zero]
  rw [hz, hn, mul_zero]
  exact fun h => mul_ne_zero (factor_ne hp) (mul_ne_zero (mul_ne_zero h₂ h₂) hm) (h.mp rfl)

/-- Arbitrarily grouped tensor powers remain inequivalent under the
full local unitary group at the fourteen labelled parties. -/
theorem not_grouped (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive)
    (D : Type*) [Fintype D] [Nonempty D] :
    ¬ Tensor.Grouped D (readout p) ψ (twist t) (twist (-t)) := by
  intro h
  obtain ⟨_,_,π,τ,hd⟩ := absolute_upper hp ht hψ
  exact hd (norm_eq_of_pow_eq Fintype.card_ne_zero (h.moment_pow_eq π τ))

end PhaseScales.Seven
