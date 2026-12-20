import RotatingProducts.PivotCharts.Bridge

/-! No factorization or basis comparison occurs among the hypotheses
of the intrinsic quotient estimate. -/

noncomputable section

namespace PivotCharts

open RotatingProducts Matrix

/-- The profiles f and g may be any nonnegative exterior sizes comparable
to the maximum minor norms. The threshold and both witness tests use
these same profiles. All constants can be chosen uniformly in the field. -/
theorem profile_quotient (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : Type*} [NormedField K] (A B : Square K n) (f g : ℕ → ℝ),
      A.det ≠ 0 → B.det ≠ 0 →
      Related n C (exteriorSize A) f → Related n C (exteriorSize B) g →
      Related n C f g → Shared A B f g C → BoundedEntries (B⁻¹ * A) D := by
  let b : ℝ := n.factorial
  let H := scaleCost n b ^ 2 * C
  let L := max (max b (H * C * H)) (max (H * C) (C * H ^ 4))
  have hb : 1 ≤ b := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hb0 := zero_le_one.trans hb
  have hbc : b ≤ L := le_max_of_le_left (le_max_left ..)
  have hh : 0 < H := zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (scaleCost_one hb0)) hc)
  have hc0 := zero_le_one.trans hc
  obtain ⟨D,hD,hq⟩ := uniform_quotient n L (hb.trans hbc)
  refine ⟨D,hD,?_⟩
  intro K inst A B f g ha hb' hA hB comp out
  obtain ⟨X, rfl, hX⟩ := factorial_chart A ha
  obtain ⟨Y, rfl, hY⟩ := factorial_chart B hb'
  have ax : Related n H X.mass f :=
    Related.trans (size_comparison hb0 hX) hA (sq_nonneg _) hc0
  have ay : Related n H Y.mass g :=
    Related.trans (size_comparison hb0 hY) hB (sq_nonneg _) hc0
  rw [inv_eq_left_inv Y.inverse_matrix]
  exact hq X Y (bounded_raise hX hbc) (bounded_raise hY hbc)
    (compare_charts ax ay comp hc0 hh.le (le_max_of_le_left (le_max_right ..)))
    (out.transfer ax ay hc0 hh (le_max_of_le_right (le_max_right ..))
      (le_max_of_le_right (le_max_left ..)))

/-- For maximum minor norms, only the two matrices, comparability of
their sizes and the common exterior witnesses at large gaps are inputs. -/
theorem intrinsic_quotient (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : Type*} [NormedField K] (A B : Square K n),
      A.det ≠ 0 → B.det ≠ 0 →
      Related n C (exteriorSize A) (exteriorSize B) →
      Shared A B (exteriorSize A) (exteriorSize B) C → BoundedEntries (B⁻¹ * A) D := by
  obtain ⟨D,hD,hq⟩ := profile_quotient n C hc
  refine ⟨D,hD,?_⟩
  intro K inst A B ha hb
  have self (T : Square K n) : Related n C (exteriorSize T) (exteriorSize T) := by
    intro l _
    have h := le_mul_of_one_le_left (size_nonneg T l) hc
    exact ⟨h,h⟩
  exact hq A B _ _ ha hb (self A) (self B)

end PivotCharts
