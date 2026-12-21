import ContactProfiles.Quotient

/-! The domination and stability tests on a compact quotient with dense
actual lifts. They refer to the original heights on the entire cone. -/

noncomputable section
open Set

namespace ContactProfiles.QuotientData

variable {X E Y : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Section X E} (Q : QuotientData S Y)

/-- The ratios with positive normalizing height. -/
def ratios : Set ℝ := {v | ∃ y, 0 < Q.h y ∧ Q.R y / Q.h y = v}

theorem lower_iff (hd : Dense Q.actual) (b : ℝ) :
    b ∈ lowerBounds Q.ratios ↔ ∀ x, b ≤ S.F x := by
  constructor
  · intro h
    have hi : Q.actual ⊆ {x | b ≤ S.F x} := by
      rintro x ⟨y, hy, _, he⟩
      exact h ⟨y, hy, he⟩
    intro x
    exact closure_minimal hi (isClosed_le continuous_const S.continuous_F) (hd x)
  · intro h
    rintro _ ⟨y, hy, rfl⟩
    exact (h _).trans (Q.lower y hy)

theorem minimum [CompactSpace X] [Nonempty X] (hd : Dense Q.actual) :
    ∃ x, (∀ z, S.F x ≤ S.F z) ∧ IsGLB Q.ratios (S.F x) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty S.continuous_F.continuousOn
  have hm (z : X) : S.F x ≤ S.F z := hx (mem_univ z)
  refine ⟨x, hm, (Q.lower_iff hd _).mpr hm, ?_⟩
  intro b hb
  exact (Q.lower_iff hd b).mp hb x

def dominates (g : Y → ℝ) : Prop := ∃ C ≥ 0, ∀ y, g y ≤ C * Q.R y

theorem dominates_h_iff (hd : Dense Q.actual) :
    Q.dominates Q.h ↔ ∃ b > 0, ∀ x, b ≤ S.F x := by
  constructor
  · rintro ⟨C, hC, hc⟩
    have hd' : 0 < C + 1 := by linarith
    refine ⟨1 / (C + 1), one_div_pos.mpr hd', (Q.lower_iff hd _).mp ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_div_iff₀ hd' hy, one_mul, mul_add, mul_one, mul_comm (Q.R y) C]
    exact (hc y).trans (le_add_of_nonneg_right (Q.R_nonneg y))
  · rintro ⟨b, hb, h⟩
    refine ⟨b⁻¹, (inv_pos.mpr hb).le, ?_⟩
    intro y
    rcases (Q.h_nonneg y).eq_or_lt with h0 | hy
    · rw [← h0]
      exact mul_nonneg (inv_pos.mpr hb).le (Q.R_nonneg y)
    exact (le_inv_mul_iff₀ hb).mpr ((le_div_iff₀ hy).mp ((h _).trans (Q.lower y hy)))

/-- The family version of domination. The upstream normal-face calculation
supplies a distinguished h in the family that majorizes every other member
up to an individual nonnegative factor. -/
theorem domination_iff [CompactSpace X] (hd : Dense Q.actual)
    (N : Set (Y → ℝ)) (hh : Q.h ∈ N)
    (hN : ∀ g ∈ N, ∃ C ≥ 0, ∀ y, g y ≤ C * Q.h y) :
    (∀ g ∈ N, Q.dominates g) ↔ ∀ x, 0 < S.F x := by
  constructor
  · intro hall
    obtain ⟨b, hb, h⟩ := (Q.dominates_h_iff hd).mp (hall Q.h hh)
    exact fun x => hb.trans_le (h x)
  · intro hpos
    have hd' : Q.dominates Q.h := by
      apply (Q.dominates_h_iff hd).mpr
      by_cases hx : Nonempty X
      · obtain ⟨x, hm, _⟩ := Q.minimum hd
        exact ⟨S.F x, hpos x, hm⟩
      · exact ⟨1, zero_lt_one, fun x => (hx ⟨x⟩).elim⟩
    obtain ⟨C, hC, hc⟩ := hd'
    intro g hg
    obtain ⟨D, hD, h⟩ := hN g hg
    refine ⟨D * C, mul_nonneg hD hC, ?_⟩
    intro y
    rw [mul_assoc]
    exact (h y).trans (mul_le_mul_of_nonneg_left (hc y) hD)

/-- Stability concerns equality of the full zero sets, including the
normalizing kernel. -/
def stable : Prop :=
  ∃ τ > 0, ∀ p : E, ‖p‖ ≤ τ → Q.feasible p →
    {y | Q.R y + Q.eval y p = 0} = {y | Q.R y = 0}

theorem kernel (p : E) {y : Y} (hy : Q.h y = 0) : Q.R y + Q.eval y p = Q.R y := by
  rw [Q.scale, hy, zero_mul, add_zero]

theorem zero_iff_no_new [CompactSpace X] (hd : Dense Q.actual) (t : ℝ) :
    Q.actualProfile t = 0 ↔
      ∀ p : E, ‖p‖ ≤ t → Q.feasible p →
        {y | Q.R y + Q.eval y p = 0} = {y | Q.R y = 0} := by
  constructor
  · intro h p hp hf
    ext y
    change Q.R y + Q.eval y p = 0 ↔ Q.R y = 0
    rcases (Q.h_nonneg y).eq_or_lt with h0 | hy
    · rw [Q.kernel p h0.symm]
    have hR : 0 < Q.R y :=
      lt_of_le_of_ne (Q.R_nonneg y) fun h' => hy.ne' (Q.old y h'.symm)
    have he : Q.R y + Q.eval y p ≠ 0 := by
      intro hz
      have hh : Q.R y / Q.h y ∈ Q.newHeights t :=
        Or.inr ⟨y, hy, hR, p, hp, hf, hz, rfl⟩
      have hbd : BddAbove (Q.newHeights t) := by
        rw [Q.newHeights_eq hd]
        exact S.heights_bounded _ _
      exact (div_pos hR hy).not_ge ((le_csSup hbd hh).trans h.le)
    exact iff_of_false he hR.ne'
  · intro hn
    refine le_antisymm ?_ ?_
    · refine csSup_le (s := Q.newHeights t) ⟨0, Or.inl rfl⟩ ?_
      rintro _ (rfl | ⟨y, _, hR, p, hp, hf, hz, rfl⟩)
      · exact le_rfl
      · have hm : y ∈ {z | Q.R z + Q.eval z p = 0} := hz
        rw [hn p hp hf] at hm
        exact (hR.ne' hm).elim
    · rw [Q.actualProfile_eq hd]
      exact S.profile_nonneg _ _

theorem stability_iff [CompactSpace X] (hd : Dense Q.actual) :
    Q.stable ↔ ∃ τ > 0, ∀ t, 0 ≤ t → t ≤ τ → Q.actualProfile t = 0 := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    exact ⟨τ, hτ, fun t _ ht => (Q.zero_iff_no_new hd t).mpr
      fun p hp => h p (hp.trans ht)⟩
  · rintro ⟨τ, hτ, h⟩
    exact ⟨τ, hτ, (Q.zero_iff_no_new hd τ).mp (h τ hτ.le le_rfl)⟩

end ContactProfiles.QuotientData
