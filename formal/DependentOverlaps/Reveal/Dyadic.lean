import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite dyadic estimate for revealing coordinates in random order.
All logarithms in these modules are natural.  The proof works without
assuming monotonicity of the normalized conditional entropies.
-/

noncomputable section

namespace DependentOverlaps.Reveal

variable {n : ℕ} {a B : ℝ} {u k : ℕ → ℝ}

/-- The one-coordinate inequality at a cut with `i+1` unknown letters. -/
structure CutBounds (n : ℕ) (a B : ℝ) (u k : ℕ → ℝ) : Prop where
  positive : 0 < a
  entropy : ∀ i ≤ n, 0 ≤ u i ∧ u i ≤ B
  kl : ∀ i ≤ n, 0 ≤ k i
  decrease : ∀ i < n, k (i+1) ≤ k i
  step : ∀ i < n, a ≤ (i : ℝ) * (u (i+1) - u i) + k i - k (i+1)

namespace CutBounds

theorem antitone (h : CutBounds n a B u k) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : k j ≤ k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.decrease j hj).trans (ih (by omega))

private theorem windowStep (h : CutBounds n a B u k) {m i : ℕ}
    (hm : 0 < m) (hmi : m ≤ i) (hi : i < 2*m) (hin : i < n) :
    a / 2 ≤ (m : ℝ) * (u (i+1) - u i) + k i - k (i+1) := by
  have hpos : (0 : ℝ) < i := by exact_mod_cast hm.trans_le hmi
  have hl : (m : ℝ) ≤ i := by exact_mod_cast hmi
  have hr : (i : ℝ) < 2 * m := by exact_mod_cast hi
  apply le_of_mul_le_mul_left _ hpos
  have h₁ := mul_le_mul_of_nonneg_right hr.le h.positive.le
  have h₂ := mul_le_mul_of_nonneg_left (h.step i hin) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have h₃ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (h.decrease i hin))
  linarith only [h₁, h₂, h₃]

theorem window (h : CutBounds n a B u k) (m : ℕ) (hm : 0 < m)
    (hmn : 2*m ≤ n) :
    a / 2 * m ≤ (m : ℝ) * (u (2*m) - u m) + k m - k (2*m) := by
  have aux (r : ℕ) (hr : r ≤ m) :
      a / 2 * r ≤ (m : ℝ) * (u (m+r) - u m) + k m - k (m+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hs := h.windowStep (i := m+r) hm (by omega) (by omega) (by omega)
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [hs, ih (by omega)]
  simpa only [two_mul] using aux m le_rfl

theorem dyadic (h : CutBounds n a B u k) (m : ℕ) (hm : 0 < m)
    (L : ℕ) (hn : m * 2^L ≤ n) :
    a / 2 * m * L ≤ (m : ℝ) * (u (m * 2^L) - u m) + k m - k (m * 2^L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : 1 ≤ (2 : ℕ)^L := by exact Nat.succ_le_of_lt (by positivity)
    have ht : 0 < m * 2^L := Nat.mul_pos hm hp
    rw [show m * 2^(L+1) = 2 * (m * 2^L) by ring] at hn ⊢
    have hw := h.window _ ht hn
    have hd := h.antitone (i := m * 2^L) (j := 2 * (m * 2^L)) (by omega) hn
    have hl : (1 : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hp
    have hscaled :
        a / 2 * m ≤ (m : ℝ) * (u (2 * (m * 2^L)) - u (m * 2^L)) +
          k (m * 2^L) - k (2 * (m * 2^L)) := by
      push_cast at hw
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^L by positivity)
      linarith only [hw, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hd)]
    rw [Nat.cast_succ]
    linarith only [hscaled, ih (by omega)]

end CutBounds

end DependentOverlaps.Reveal
