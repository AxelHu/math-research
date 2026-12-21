import SemigroupLimits.HigherSumset
import SemigroupLimits.DualUpper
import SemigroupLimits.DualLower

/-!
# The finite-band dual estimate from primitive ratios

This is a two-sided test for any polynomial on a higher signed sumset.
No upper bound on frequency height is required, and the lower bound
allows an arbitrary complex target. The statement leaves only the
arithmetic finiteness input as a hypothesis on the alphabet.
-/

namespace SemigroupLimits

noncomputable section
open Set

/-- W is exactly the part of the polynomial outside the band. -/
theorem dual_estimate {n : ℕ} {S : Set ℤ} {R : Finset ℚ} {B : ℤ} {P : Wave}
    (hR : Ratios (4*n) S R) (h0 : 0 ∈ S) (hS : ∀ x ∈ S, -x ∈ S)
    (hB : 0 ≤ B) (hP : Modes (Sumset n S) P) :
    ∃ W D : Wave, P = W + D ∧ Modes {k : ℤ | B < |k|} W ∧ Modes (Icc (-B) B) D ∧
      (∀ f, GapDensity B f → 4 * ‖avg (P*f) - avg P‖^2 ≤ energy W) ∧
      (∀ z : ℂ, ∃ f, GapDensity B f ∧
        energy W ≤ 1024 * fourthConstant n R * ‖avg (P*f) - z‖^2) := by
  obtain ⟨U,L,D,he,hU,hL,hD⟩ := hP.cut B
  have h₁ := hR.fourth_bound h0 hS (hU.mono Set.inter_subset_left)
  have h₂ := hR.fourth_bound h0 hS (hL.mono Set.inter_subset_left)
  have hu := hU.mono Set.inter_subset_right
  have hl := hL.mono Set.inter_subset_right
  refine ⟨U+L,D,he,?_,hD,?_,?_⟩
  · apply Modes.add
    · exact hu.mono fun k hk => lt_of_lt_of_le (mem_Ioi.mp hk) (le_abs_self k)
    · apply hl.mono
      intro k hk
      have ht : B < -k := by rw [mem_Iio] at hk; omega
      exact ht.trans_le (neg_le_abs k)
  · intro f hf
    rw [he]
    exact dual_upper hf hD _
  · intro z
    rw [he]
    exact dual_lower hB hu hl hD (fourthConstant_pos _ _) h₁ h₂ z

end
end SemigroupLimits
