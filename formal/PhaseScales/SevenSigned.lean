import PhaseScales.SevenCoordinates
import PhaseScales.Signed

/-!
# Signed integer coefficients at the seven cubic sites

The two elementary responses are proportional to 1+z and 1-z with a
common nonzero factor. Applying signed weights a+b and a-b recovers
a+zb. No square root or field-dependent inverse is used in the weights.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.MDS PhaseDetection.Glue PhaseDetection.Refinement

variable {p : ℕ} [Fact p.Prime]

theorem at_anchor (hp : 5 < p) (i j : Fin 5) :
    Anchored (readout p) 2 3 ((sample hp i).delta (sample hp j)) :=
  ⟨3,le_rfl,(sample hp i).probe (sample hp j) (full hp),rfl⟩

/-- A rank-one probe at the common site. The response works for all z. -/
theorem signed_probe (hp : 5 < p) (a b : ℤ) :
    ∃ k ≤ signedBound (max a.natAbs b.natAbs),
      ∃ (q : QuadraticForm (ZMod p) (Cubic p) → ZMod p)
        (P : Probe (readout p) (Fin k) q), P.col = 2 ∧
        ∀ z, q (twist z) = 8 * factor p * ((a : ZMod p) + z * b) := by
  have h := signed_four (at_anchor hp 0 1) (at_anchor hp 2 3)
    (full hp).inj (((full hp).wiring (by decide)).1 2) _ (sample hp 0).ua a b
  obtain ⟨k,hk,P,hP⟩ := h
  refine ⟨k,hk,_,P,hP,fun z => ?_⟩
  rw [first_twist, second_twist]
  ring

/-- A linear parameter on the whole matching space, independent of z. -/
theorem signed_test (hp : 5 < p) (a b : ℤ) :
    ∃ k ≤ signedBound (max a.natAbs b.natAbs),
      ∃ (π τ : Fin 7 → Equiv.Perm (Fin k))
        (w : matchingSpace (readout p) π τ →ₗ[ZMod p] ZMod p),
        Function.Surjective w ∧ ∀ z (X : matchingSpace (readout p) π τ), defect (twist z) X.val.1 X.val.2 =
          8 * factor p * ((a : ZMod p) + z * b) * (w X) ^ 2 := by
  obtain ⟨k,hk,q,P,_,he⟩ := signed_probe hp a b
  refine ⟨k,hk,P.first,P.second,P.parameter,P.parameter_surjective,fun z X => ?_⟩
  rw [P.defect_eq, he]

end PhaseScales.Seven
