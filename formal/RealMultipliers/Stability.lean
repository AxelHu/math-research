import RealMultipliers.CyclicGap

/-! Stability at the actual diameter rate, with no increase in that rate. -/
noncomputable section
namespace RealMultipliers
open Blocks

variable {ι : Type*} [Finite ι] [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {q : ℝ}

/-- All logarithms in the conclusion are chosen individually. Their
exponentials give the exact ratio. The constant is independent of the two
words, their length, the number of mismatches and the window size. -/
theorem Family.cyclic_stability (F : Family Ω φ) (hq : 0 < q) (hs : q < 1)
    (rate : DiameterRate Ω φ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 0 < k → ∀ (u v : List ι), u ≠ [] → v ≠ [] →
      u.length = v.length →
      (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        ∃ t : ℂ, Complex.exp t = deriv (word φ u) y / deriv (word φ v) z ∧
          ‖t‖ ≤ C * (min u.length (k * changes u v) : ℕ) * q^k := by
  obtain ⟨x, A, P⟩ := F.probe hq hs rate
  have hA := P.constant
  have hd := sub_pos.mpr hs
  let B := 2*A/(1-q) * (1 + 1/(1-q))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B / q, by positivity, ?_⟩
  rintro (_ | k) hk u v hu hv he hc y hy z hz fy fz
  · omega
  have hgap := P.periodic_gap he (List.perm_iff_count.mpr hc) hu hv hy hz fy fz
  obtain ⟨t, ht, hnorm⟩ := hgap.cancel (F.word_regular v hz)
  refine ⟨t, by rwa [mul_one] at ht, ?_⟩
  apply hnorm.trans
  apply (allowance_upper hq hs hA (changes_le_length u v) k).trans
  apply le_of_eq
  change B * affected u.length (changes u v) (k+1) * q^k =
    B / q * affected u.length (changes u v) (k+1) * q^(k+1)
  rw [pow_succ]
  field_simp

end RealMultipliers
