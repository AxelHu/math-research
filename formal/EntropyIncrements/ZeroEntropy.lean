import EntropyIncrements.Countable.Product

/-!
# Zero entropy and translations on countable supports

The signal can merge labels. Equality of the fibres suffices to
identify the entropies, with no injectivity assumption on the labels.
-/

noncomputable section
open Finset Real

namespace EntropyIncrements.Gauss

variable {Ω G D : Type*} {w : Ω → ℝ}

theorem countable_fibres (w : Ω → ℝ) {Y : Ω → G} {Z : Ω → D}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) :
    countableEntropy w Y = countableEntropy w Z := by
  classical
  unfold countableEntropy countableAtom
  simp only [h]

theorem countable_translate [AddCommGroup G] (w : Ω → ℝ) (Y : Ω → G) (z : G) :
    countableEntropy w (fun a => z + Y a) = countableEntropy w Y :=
  countable_fibres w (fun _ _ => add_right_inj _)

variable (hw : ∀ i, 0 < w i) (hs : HasSum w 1)

include hw hs

theorem countable_nonneg (Y : Ω → G) : 0 ≤ countableEntropy w Y := by
  exact tsum_nonneg fun i => mul_nonneg (hw i).le (neg_nonneg.mpr
    (Real.log_nonpos (countableAtom_pos w Y hw hs i).le (countableAtom_le_one w Y hw hs i)))

theorem strict_atom (Y : Ω → G) (i j : Ω) (hne : Y j ≠ Y i) :
    countableAtom w Y i < 1 := by
  classical
  have hi := countableAtom_summable w Y hw hs i
  refine lt_of_lt_of_eq (hi.tsum_lt_tsum (i := j) ?_ ?_ hs.summable) hs.tsum_eq
  · intro a
    dsimp only
    split
    · exact le_rfl
    exact (hw a).le
  simpa only [if_neg hne] using hw j

theorem countable_positive (he : Summable (fun i => w i * (-log (w i))))
    (Y : Ω → G) (i j : Ω) (hne : Y j ≠ Y i) : 0 < countableEntropy w Y := by
  have hi := countableEntropy_summable w Y hw hs he
  have hp := Real.log_neg (countableAtom_pos w Y hw hs i) (strict_atom hw hs Y i j hne)
  exact (mul_pos (hw i) (neg_pos.mpr hp)).trans_le (hi.le_tsum i fun k _ =>
    mul_nonneg (hw k).le (neg_nonneg.mpr
      (Real.log_nonpos (countableAtom_pos w Y hw hs k).le (countableAtom_le_one w Y hw hs k))))

theorem countable_zero_iff (he : Summable (fun i => w i * (-log (w i))))
    (Y : Ω → G) :
    countableEntropy w Y = 0 ↔ ∀ a b, Y a = Y b := by
  constructor
  · intro h a b
    exact by_contra fun hne => (countable_positive hw hs he Y b a hne).ne' h
  intro h
  classical
  have ha (i : Ω) : countableAtom w Y i = 1 := by
    simp only [countableAtom,if_pos (h _ _),hs.tsum_eq]
  simp [countableEntropy,ha]

end EntropyIncrements.Gauss
