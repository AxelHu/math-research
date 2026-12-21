import CutOverlaps.TestScale

/-! Applying the original exponential per-map testing bounds
to the finite dyadic component construction. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Decision

variable {A Ω M : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Ω] [PseudoMetricSpace M]
    {b N k : ℕ} {τ γ L β : ℝ}

theorem band_size (size : b ≤ N) (wide : 1+N*symbolBits (Fintype.card A) ≤ τ*L) :
    tolerance (k + τ*L) ≤ mesh (Word A b) k := by
  apply proposal_gap size
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [wide]

theorem false_size (size : b ≤ N)
    (rare : 2 + (2+symbolBits (Fintype.card A))*N + N*symbolBits (Fintype.card A) ≤ γ*L) :
    tolerance (γ*L) ≤ (decisionFloor A N / 2) / Fintype.card (Word A b) := by
  have h := proposal_gap size rare
  rw [half_floor] at h
  exact h

theorem raw_band (size : b ≤ N) (wide : 1+N*symbolBits (Fintype.card A) ≤ τ*L)
    (rare : 2 + (2+symbolBits (Fintype.card A))*N + N*symbolBits (Fintype.card A) ≤ γ*L)
    {Q : Measure Ω} {P O : Cells Ω} {U : Set Ω} {code : Ω → Word A b} {x : Word A b → M}
    (given : ∀ i ∈ code '' U, ∃ E, ∃ mE : MeasurableSet E, O.refines (Cells.flag E mE) ∧
      (∀ z ∈ U, code z = i → β * Q.real (P.atPoint z) ≤ Q.real (E ∩ P.atPoint z)) ∧
      (∀ z ∈ U, tolerance (k + τ*L) ≤ dist (x i) (x (code z)) →
        dist (x i) (x (code z)) ≤ tolerance k →
        Q.real (E ∩ P.atPoint z) ≤ tolerance (γ*L) * Q.real (P.atPoint z))) :
    AtBand Q P O U code x k β (decisionFloor A N / 2) := by
  intro i hi
  obtain ⟨E,mE,read,good,bad⟩ := given i hi
  refine ⟨⟨E,mE,read,good,?_⟩⟩
  intro z hz low high
  exact (bad z hz ((band_size size wide).trans low.le) high).trans
    (mul_le_mul_of_nonneg_right (false_size size rare) measureReal_nonneg)

end CutOverlaps.Grid
