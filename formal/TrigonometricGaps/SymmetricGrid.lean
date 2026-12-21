import TrigonometricGaps.SymmetricGridLaw

/-!
# Equality and uniqueness for symmetric frequencies

Section 4 of Preprint 325. The analytic input is the nonnegative test
on the scaled interval with zeros confined to the grid. All probability
statements concern arbitrary laws on a translated closed real interval.
-/

noncomputable section

open Set MeasureTheory

namespace TrigonometricGaps.SymmetricGrid

/-- The opposite-pairs bound for symmetric frequencies and its sharp
coefficient criterion. The variable of Q is L times the displacement
from the interval centre. -/
theorem criterion {m : ℕ} [NeZero m] {a : Fin m → ℝ} {L : ℝ}
    (ha : StrictMono a) (hp : ∀ i, 0 < a i) (hs : ∀ i, a i + a i.rev = L)
    (hQ : ∃ Q, Exchange.Band (Set.range (fun i => 2 * Real.pi * a i / L)) Q ∧
      (∀ x ∈ Set.Icc (-(m : ℝ) / 2) ((m : ℝ) / 2), 0 ≤ (Q x).re) ∧
      ∀ x ∈ Set.Icc (-(m : ℝ) / 2) ((m : ℝ) / 2), (Q x).re = 0 →
        ∃ l : Fin (m + 1), x = (l.val : ℝ) - (m : ℝ) / 2) :
    (m : ℝ) / L ≤ Dual.M a ∧ (Dual.M a = (m : ℝ) / L ↔ Good L a) := by
  change Contact L a at hQ
  have hL := period_pos hp hs
  have hu := below_period hp hs
  have hlen : 0 ≤ (m : ℝ) / L := by positivity
  have hlow : (m : ℝ) / L ≤ Dual.M a := by
    by_contra! hshort
    obtain ⟨μ, hμ, hsup, hz⟩ :=
      (Dual.supportsDual_iff_M_le hp 0 (Dual.M_pos hp).le).mpr le_rfl
    have hbig : μ.support ⊆ Icc (0 - (m : ℝ) / L / 2) (0 + (m : ℝ) / L / 2) := by
      intro x hx
      obtain ⟨hl, hr⟩ := hsup hx
      exact ⟨by linarith, by linarith⟩
    have hleft := (hsup (hQ.endpoints hL ha hp hu hbig hz).1).1
    linarith
  refine ⟨hlow, ?_, ?_⟩
  · intro he
    obtain ⟨μ, hμ, hsup, hz⟩ := (Dual.supportsDual_iff_M_le hp 0 hlen).mpr he.le
    exact hQ.good hL ha hp hu hsup hz
  · intro hg
    have hdual : Dual.SupportsDual a 0 ((m : ℝ) / L) :=
      ⟨atomic L 0 (weights L a), hg.dual hL hp hu 0⟩
    exact le_antisymm ((Dual.supportsDual_iff_M_le hp 0 hlen).mp hdual) hlow

variable {m : ℕ} [NeZero m] {a : Fin m → ℝ} {L : ℝ}

/-- At the predicted length, every dual law has exactly these Fourier
zeros. The frequency t may be any real number. -/
theorem fourier_iff (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a i + a i.rev = L) (hQ : Contact L a)
    {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) (t : ℝ) :
    Dual.fourier μ t = 0 ↔ ∃ i, ∃ k : ℤ, t = a i + k * L := by
  have hL := period_pos hp hs
  have hu := below_period hp hs
  have hw : ∀ l, 0 ≤ masses m L c μ l := fun _ => measureReal_nonneg
  have he := hQ.massPoly_eq hL ha hp hu hsup hz
  rw [hQ.decompose hL hsup hz, atomic_fourier_iff hw, he, polynomial_zero_iff hL hp hu]

/-- The dual probability is unique for each fixed centre, even among
probabilities with no symmetry assumption. -/
theorem unique (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a i + a i.rev = L) (hQ : Contact L a) (hg : Good L a) (c : ℝ) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) ∧
      ∀ i, Dual.fourier μ (a i) = 0 := by
  have hL := period_pos hp hs
  have hu := below_period hp hs
  refine ⟨atomic L c (weights L a), hg.dual hL hp hu c, ?_⟩
  rintro μ ⟨hμ, hsup, hz⟩
  exact hQ.eq_atomic hL ha hp hu hsup hz

/-- A version of uniqueness that takes the numerical equality as input. -/
theorem unique_of_eq (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a i + a i.rev = L) (hQ : Contact L a)
    (he : Dual.M a = (m : ℝ) / L) (c : ℝ) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) ∧
      ∀ i, Dual.fourier μ (a i) = 0 :=
  unique ha hp hs hQ ((criterion ha hp hs hQ).2.mp he) c

end TrigonometricGaps.SymmetricGrid
