import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Converting Roth's exceptional set into a height bound

This file treats the rational ground field example. The hypothesis
`RothFinite θ t` is the finiteness assertion of Roth's theorem for the
exponent `1 + t`. It is indexed by rational values, so repeated
representations of the same rational need not form a finite set.
-/

namespace TrialitySlices

/-- Rational values admitting an exceptionally good approximation. -/
def exceptional (θ t : ℝ) : Set ℚ :=
  {x | ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧ |θ - (x : ℝ)| < |(b : ℝ)| ^ (-(t + 1))}

def RothFinite (θ t : ℝ) : Prop := (exceptional θ t).Finite

private theorem finite_gap {θ : ℝ} (hθ : Irrational θ) (s : Set ℚ) (hs : s.Finite) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ s, c ≤ |θ - (x : ℝ)| := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨c, hc, hc1, h⟩ := ih
    refine ⟨min c |θ - (x : ℝ)|, lt_min hc (abs_pos.mpr (sub_ne_zero.mpr (hθ.ne_rat x))),
      (min_le_left _ _).trans hc1, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hs'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h y hs')

private theorem abs_int_lower {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  have h : 1 ≤ |n| := Int.add_one_le_of_lt (abs_pos.mpr hn)
  exact_mod_cast h

theorem rational_gap {θ t : ℝ} (hθ : Irrational θ) (ht : 0 ≤ t)
    (hf : RothFinite θ t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ a b : ℤ, b ≠ 0 →
      c ≤ |θ - (a : ℝ) / b| * |(b : ℝ)| ^ (t + 1) := by
  obtain ⟨c, hc, hc1, h⟩ := finite_gap hθ _ hf
  refine ⟨c, hc, hc1, ?_⟩
  intro a b hb
  have hb1 := abs_int_lower hb
  have hpos : 0 < |(b : ℝ)| := zero_lt_one.trans_le hb1
  have hcast : (((a : ℚ) / b : ℚ) : ℝ) = (a : ℝ) / b := by push_cast; rfl
  by_cases hx : (a : ℚ) / b ∈ exceptional θ t
  · have h₁ := h _ hx
    rw [hcast] at h₁
    exact h₁.trans (le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow hb1 (by positivity)))
  · have hn : |(b : ℝ)| ^ (-(t + 1)) ≤ |θ - (a : ℝ) / b| := by
      by_contra! he
      exact hx ⟨a, b, hb, rfl, by rwa [hcast]⟩
    rw [Real.rpow_neg hpos.le] at hn
    apply hc1.trans
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos (t + 1))).mp (by simpa only [one_div] using hn)

/-- The bound is uniform in every upper height `H` for the second integer.
The case of a zero second integer is included. -/
theorem linear_form_gap {θ t : ℝ} (hθ : Irrational θ) (ht : 0 ≤ t)
    (hf : RothFinite θ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a b : ℤ) (H : ℝ), a ≠ 0 ∨ b ≠ 0 →
      1 ≤ H → |(b : ℝ)| ≤ H → c ≤ |(a : ℝ) + θ * b| * H ^ t := by
  obtain ⟨c, hc, hc1, h⟩ := rational_gap hθ ht hf
  refine ⟨c, hc, ?_⟩
  intro a b H hn hH hb
  by_cases hz : b = 0
  · subst b
    have ha := abs_int_lower (hn.resolve_right (not_not.mpr rfl))
    simpa only [Int.cast_zero, mul_zero, add_zero] using
      hc1.trans (one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hH ht))
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hz
  have hg := h (-a) b hz
  rw [Int.cast_neg, Real.rpow_add_one (abs_ne_zero.mpr hb'), mul_comm (_ ^ t),
    ← mul_assoc, ← abs_mul] at hg
  have he : (θ - -(a : ℝ) / b) * b = (a : ℝ) + θ * b := by
    field_simp
    ring
  rw [he] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hb ht) (abs_nonneg _))

end TrialitySlices
