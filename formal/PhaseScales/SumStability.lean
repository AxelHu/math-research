import PhaseScales.Degenerate
import PhaseScales.Stability

/-!
# Stability of the complex quadratic sums

The absolute values are controlled by rank alone. Equality as complex
numbers follows from the quadratic characters of common maximal minors.
-/

namespace PhaseScales

open Matrix Module LinearMap Finset PhaseDetection

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

theorem matSum_norm_rank (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (A : Matrix I I F) (hs : A.IsSymm) :
    ‖(Fintype.card F : ℂ) ^ A.rank‖ * ‖matSum ψ A‖ =
      ‖(Fintype.card F : ℂ) ^ Fintype.card I‖ * ‖quadraticSum ψ 1 ^ A.rank‖ := by
  obtain ⟨J, hJ, dJ, f, _, hr, hd⟩ := exists_max_principal A hs
  rw [← norm_mul, matSum_principal hF hψ A hs f hr hd, norm_mul, norm_mul]
  rcases quadraticChar_dichotomy hd with h | h <;> simp [h]

theorem matSum_norm_eq (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {A B : Matrix I I F} (ha : A.IsSymm) (hb : B.IsSymm) (hr : A.rank = B.rank) :
    ‖matSum ψ A‖ = ‖matSum ψ B‖ := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero A.rank hn))
  rw [matSum_norm_rank hF hψ A ha, hr, matSum_norm_rank hF hψ B hb]

variable {p C N : ℕ} [Fact p.Prime] {t : ZMod p}

theorem matSum_spec_eq (ht : t ^ 2 = 2) (hF : ringChar (ZMod p) ≠ 2)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (A : Matrix I I OrderTwo) (hs : A.IsSymm)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C) (hp : (C ^ N) ^ 2 < p)
    (hN : (spec ht A).rank ≤ N) (hN' : (spec (neg_root ht) A).rank ≤ N)
    (hb : NormBox p (C ^ N)) :
    matSum ψ (spec ht A) = matSum ψ (spec (neg_root ht) A) := by
  obtain ⟨J, hJ, dJ, f, _, h₁, h₂, hd₁, hd₂, he⟩ :=
    common_principal ht A hs hC h hp hN hN' hb
  have hn : (Fintype.card (ZMod p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (spec ht A).rank hn)
  rw [matSum_principal hF hψ _ (spec_symm ht hs) f h₁ hd₁, ← h₁, h₂,
    matSum_principal hF hψ _ (spec_symm (neg_root ht) hs) f h₂ hd₂, he]

end PhaseScales
