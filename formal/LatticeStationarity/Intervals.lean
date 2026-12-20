import LatticeStationarity.Split

/-! General interval separation with an arbitrary number of blocks.
Only the genuine gaps, indexed by dropLast, are constrained. -/

noncomputable section

namespace LatticeStationarity

theorem logarithmic_mono : Monotone logarithmic := by
  intro n m h
  exact add_le_add le_rfl (Real.log_le_log (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl))

theorem digit_intervals {β : ℂ} (hn : β ≠ 0) (hc : ‖β‖ < 1) (S : Finset ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (l : List (Block ℂ)),
      (∀ p ∈ l, Allowed S p.1 ∧ p.1.length ≤ N) →
      (∀ p ∈ l.dropLast, A * (1 + Real.log (N+1)) < (p.2 : ℝ)) →
      value β (concatenate l) = 0 → ∀ p ∈ l, value β p.1 = 0 := by
  obtain ⟨A,hA,h⟩ := (complex_gap hn hc).blocks hn S
  refine ⟨A,hA,?_⟩
  intro N l ha hg
  apply h l (fun p hp => (ha p hp).1)
  intro p hp
  have hl : p ∈ l := List.dropLast_subset l hp
  exact (mul_le_mul_of_nonneg_left (logarithmic_mono (ha p hl).2) hA.le).trans_lt (hg p hp)

theorem transcendental_intervals {β : ℂ} (ht : Transcendental ℚ β) (S : Finset ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : List (Block ℂ)),
      (∀ p ∈ l, Allowed S p.1) →
      (∀ p ∈ l.dropLast, A < (p.2 : ℝ)) →
      value β (concatenate l) = 0 → ∀ p ∈ l, value β p.1 = 0 := by
  have hn : β ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  exact (transcendental_gap ht).blocks hn S

/-- The coefficient in the algebraic case keeps all contracting
places and only the neutral infinite places contribute length.
The digits may lie in a completely arbitrary field extension. -/
theorem sharp_intervals {K L : Type*} [Field K] [NumberField K] [Field L]
    (φ : K →+* L) {β : K} (hn : β ≠ 0)
    (w : NumberField.InfinitePlace K) (hw : w β < 1) (S : Finset L) :
    ∃ A : ℝ, 0 < A ∧ ∀ l : List (Block L),
      (∀ p ∈ l, Allowed S p.1) →
      (∀ p ∈ l.dropLast,
        A + coefficient β * Real.log (p.1.length+1) < (p.2 : ℝ)) →
      value (φ β) (concatenate l) = 0 → ∀ p ∈ l, value (φ β) p.1 = 0 :=
  ((sharp_gap hn w hw).map φ).blocks ((map_ne_zero_iff φ φ.injective).mpr hn) S

end LatticeStationarity
