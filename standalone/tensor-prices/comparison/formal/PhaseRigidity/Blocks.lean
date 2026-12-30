module

public import PhaseRigidity.Matrix

@[expose] public section

/-!
# Rank tests force proportional coefficient blocks

The index set can be different for each ordered vertex pair. For a
component it can index all dual evaluations of an internal phase class.
For distinct vertices it can index the entries of the cross bilinear form.
No linear independence of the tests is needed.
-/

namespace PhaseRigidity

open Matrix

variable {F I T : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {M : Matrix I I F} {d : ℕ} {a b : F}

theorem Near.transpose (h : Near M ((a : F) • (1 : Matrix I I F)) d) :
    Near M.transpose (a • (1 : Matrix I I F)) d := by
  unfold Near at *
  simpa only [transpose_sub,transpose_smul,transpose_one] using
    (rank_transpose (M - a • (1 : Matrix I I F))).trans_le h

theorem Near.nonzero_left (h : Near (a • (1 : Matrix I I F)) (b • M) d)
    (hu : IsUnit M) (hs : d < Fintype.card I) (hb : b ≠ 0) : a ≠ 0 := by
  intro ha
  apply hb
  apply Near.rigid hu _ hs
  rw [ha,zero_smul] at h
  rw [zero_smul]
  exact h.symm

theorem Near.normalize (h : Near (a • (1 : Matrix I I F)) (b • M) d)
    (hb : b ≠ 0) : Near M ((a/b) • (1 : Matrix I I F)) d := by
  apply Near.cancel_scale hb
  rw [smul_smul,mul_div_cancel₀ _ hb]
  exact h.symm

theorem Near.ratio (h : Near (a • (1 : Matrix I I F)) (b • M) d)
    {r : F} (hr : Near M (r • (1 : Matrix I I F)) d)
    (hs : 2*d < Fintype.card I) : a = r * b := by
  have hh := h.trans (hr.scale b)
  rw [smul_smul,mul_comm b r,← two_mul] at hh
  exact Near.rigid isUnit_one hh hs

/-- A family of near scalar block identities gives an exact scalar ratio.
When all entries vanish, the harmless ratio one is chosen. -/
theorem proportional_of_near {Q R : T → F}
    (hu : IsUnit M) (hs : 2*d < Fintype.card I)
    (h : ∀ i, Near (Q i • (1 : Matrix I I F)) (R i • M) d) :
    ∃ a : Fˣ, ∀ i, Q i = (a : F) * R i := by
  by_cases hr : ∃ i, R i ≠ 0
  · obtain ⟨i,hi⟩ := hr
    have hn := (h i).nonzero_left hu (by omega) hi
    exact ⟨Units.mk0 (Q i / R i) (div_ne_zero hn hi),
      fun j => (h j).ratio ((h i).normalize hi) hs⟩
  push Not at hr
  refine ⟨1,fun i => ?_⟩
  rw [Units.val_one,hr i,mul_zero]
  have hh := h i
  rw [hr,zero_smul] at hh
  exact Near.rigid (X := (1 : Matrix I I F)) isUnit_one
    (by rw [zero_smul]; exact hh) (by omega)

theorem near_for_active {Q R : T → F} {a : Fˣ}
    (h : ∀ i, Near (Q i • (1 : Matrix I I F)) (R i • M) d)
    (ha : ∀ i, Q i = (a : F) * R i) (hr : ∃ i, R i ≠ 0) :
    Near M ((a : F) • (1 : Matrix I I F)) d := by
  obtain ⟨i,hi⟩ := hr
  have hh := (h i).normalize hi
  rwa [ha,mul_div_cancel_right₀ _ hi] at hh

end PhaseRigidity
