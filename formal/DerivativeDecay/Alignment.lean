import DerivativeDecay.Mean

/-!
# Loss witnessed by a change of one branch

A normalized average near equality forces both its envelopes and its
input vectors to be close to equality. If two observations have this
property, the relative isometry between their branch maps must align
the two means, independently of which branch we use.
-/

namespace DerivativeDecay

noncomputable section

open scoped RealInnerProductSpace

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- v and w can have different probability vectors. -/
structure Comparison (R S : Row J E) (δ : ℝ) where
  U : J → (E →ₗᵢ[ℝ] E)
  close : ∀ i, ‖U i (R.v i) - S.v i‖ ≤ δ * (R.h i + S.h i)

variable {R S : Row J E} {δ η a : ℝ} (P : Comparison R S δ)

namespace Comparison

theorem alignment (hd : 0 ≤ δ) (ha : 0 ≤ a)
    (hr : 1 - η ≤ ‖R.mean‖) (hs : 1 - η ≤ ‖S.mean‖)
    (i : J) (hp : 2 * η ≤ R.p i * a ^ 2) (hp' : 2 * η ≤ S.p i * a ^ 2) :
    ‖P.U i R.mean - S.mean‖ ≤ 2 * a + 2 * δ * (1 + a) := by
  obtain ⟨hrv, hrh⟩ := R.near_equality i ha hp hr
  obtain ⟨hsv, hsh⟩ := S.near_equality i ha hp' hs
  have step : ‖P.U i R.mean - P.U i (R.v i)‖ ≤ a := by
    rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]
    exact hrv
  have mid := (P.close i).trans
    (mul_le_mul_of_nonneg_left (add_le_add hrh hsh) hd)
  calc
    _ ≤ ‖P.U i R.mean - P.U i (R.v i)‖ + ‖P.U i (R.v i) - S.mean‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ a + (‖P.U i (R.v i) - S.v i‖ + ‖S.v i - S.mean‖) :=
      add_le_add step (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by linarith

theorem obstruction (hd : 0 ≤ δ) (ha : 0 ≤ a)
    (hp : ∀ i, 2 * η ≤ R.p i * a ^ 2) (hp' : ∀ i, 2 * η ≤ S.p i * a ^ 2)
    {i j : J}
    (hsep : 4 * a + 4 * δ * (1 + a) < ‖P.U i R.mean - P.U j R.mean‖) :
    ‖R.mean‖ < 1 - η ∨ ‖S.mean‖ < 1 - η := by
  by_contra! h
  have hi := P.alignment hd ha h.1 h.2 i (hp i) (hp' i)
  have hj := P.alignment hd ha h.1 h.2 j (hp j) (hp' j)
  rw [norm_sub_rev] at hj
  linarith [norm_sub_le_norm_sub_add_norm_sub (P.U i R.mean) S.mean (P.U j R.mean)]

end Comparison

/-- A directional test can choose both the observation and the moving branch.
The anchor branch is allowed to move by a common isometry. -/
theorem loss_on_parent {X : Type*} (r : X → Row J E) (x : X)
    (P : ∀ y, Comparison (r x) (r y) δ)
    (hd : 0 ≤ δ) (ha : 0 ≤ a) (he : η ≤ 1 / 2)
    (hp : ∀ y i, 2 * η ≤ (r y).p i * a ^ 2)
    (htest : ∀ q : E, 1 / 2 ≤ ‖q‖ → ‖q‖ ≤ 1 →
      ∃ y i j, 4 * a + 4 * δ * (1 + a) < ‖(P y).U i q - (P y).U j q‖) :
    ∃ y, ‖(r y).mean‖ ≤ 1 - η := by
  by_cases h : ‖(r x).mean‖ < 1 - η
  · exact ⟨x, h.le⟩
  obtain ⟨y, i, j, hy⟩ := htest _ (by linarith : 1 / 2 ≤ ‖(r x).mean‖)
    (r x).mean_norm_le_one
  exact ⟨y, (((P y).obstruction hd ha (hp x) (hp y) hy).resolve_left h).le⟩

end
end DerivativeDecay
