import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! A closed interval can be quantized without choosing a measurable
nearest point. The extra integer includes the right endpoint. -/
namespace MovingExceptions.Strips

noncomputable def bin (L z : ℝ) {m : ℕ} (i : Fin m) : ℝ :=
  (2 * (i.val : ℝ) + 1) * z - L

theorem quantize {L z a : ℝ} {m : ℕ} (hz : 0 < z) (hl : L < (m:ℝ) * z)
    (ha : |a| ≤ L) : ∃ i : Fin m, |bin L z i - a| ≤ z := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  let t := (a + L) / (2 * z)
  have h2z : 0 < 2*z := by positivity
  have ht : 0 ≤ t := div_nonneg (by linarith) h2z.le
  have hm : ⌊t⌋₊ < m := (Nat.floor_lt ht).mpr ((div_lt_iff₀ h2z).mpr (by nlinarith))
  have h1 := (le_div_iff₀ h2z).mp (Nat.floor_le ht)
  have h2 := (div_lt_iff₀ h2z).mp (Nat.lt_floor_add_one t)
  refine ⟨⟨_,hm⟩,?_⟩
  simp only [bin]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MovingExceptions.Strips
