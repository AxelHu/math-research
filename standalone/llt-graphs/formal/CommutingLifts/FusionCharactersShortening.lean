module
public import CommutingLifts.FusionCharactersTableau

/-!
# Shortened vertical and cross edges as horizontal strips and ballot inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- The vertex at (i,a) lies after a letters. -/
def corr (l z : Row) := before (overlap l z)

def label (l u z : Row) : Row := fun a => mass l u a - mass u z a - corr l z a

def Fits (d x : ℤ) : Prop := -d ≤ x ∧ x ≤ d

def Vertical (l z x : Row) : Prop :=
  ∀ a, Fits (z a - l a - corr l z a - corr l z (a+1)) (x (a+1) - x a)

def Cross (l z w x y : Row) : Prop :=
  ∀ a, Fits (mass l z a - mass z w (a+1) - corr l z a - corr z w (a+1))
    (x a - y (a+1))

theorem fits_nonneg {d x : ℤ} (h : Fits d x) : 0 ≤ d := by
  unfold Fits at h
  omega

theorem corr_pos (l z : Row) (j : ℕ) : 0 ≤ corr l z j := by
  cases j with
  | zero => exact le_rfl
  | succ => exact le_max_right _ _

theorem vertical_iff (l u z : Row) :
    Vertical l z (label l u z) ↔ Horizontal l u ∧ Horizontal u z := by
  have eq (a : ℕ) :
      Fits (z a - l a - corr l z a - corr l z (a+1))
        (label l u z (a+1) - label l u z a) ↔
      l a + corr l z (a+1) ≤ u a ∧ u a + corr l z a ≤ z a := by
    unfold label Fits
    rw [mass_succ, mass_succ]
    omega
  constructor
  · intro h
    have b (a : ℕ) := (eq a).mp (h a)
    constructor
    · intro a
      have h₁ := b a
      have h₂ := b (a+1)
      have he : corr l z (a+1) = max (z (a+1) - l a) 0 := rfl
      omega
    · intro a
      have h₁ := b a
      have h₂ := corr_pos l z a
      have he : corr l z (a+1) = max (z (a+1) - l a) 0 := rfl
      omega
  · rintro ⟨h,k⟩ a
    apply (eq a).mpr
    have h₁ := h a
    have h₂ := k a
    have he : corr l z (a+1) = max (z (a+1) - l a) 0 := rfl
    constructor
    · omega
    · cases a with
      | zero => rw [show corr l z 0 = 0 from rfl]; omega
      | succ j =>
        have hp := h j
        change u (j+1) + max (z (j+1) - l j) 0 ≤ z (j+1)
        omega

theorem cross_iff (l u z v w : Row) :
    Cross l z w (label l u z) (label z v w) ↔
    Ballot (toggle l u z) z v ∧ Ballot u z (toggle z v w) := by
  have e (a : ℕ) :
      Fits (mass l z a - mass z w (a+1) - corr l z a - corr z w (a+1))
        (label l u z a - label z v w (a+1)) ↔
      excess (toggle l u z) z v a ≤ 0 ∧ excess u z (toggle z v w) a ≤ 0 := by
    unfold label excess Fits corr
    rw [mass_second, mass_first, mass_add l u z, mass_add z v w]
    omega
  unfold Cross Ballot
  simp_rw [e]
  exact forall_and

theorem label_zero (l u z : Row) : label l u z 0 = 0 := by
  simp [label, mass, corr, before]

theorem label_end {n : ℕ} {r s : ℤ} {l u z : Row}
    (h : Step n r l u) (k : Step n s u z) :
    mass l z n = r+s ∧ label l u z n = r-s := by
  unfold label corr
  rw [mass_add l u z, h.size, k.size, h.overlap_end k]
  simp

end FusionCharacters

end
end CommutingLifts
