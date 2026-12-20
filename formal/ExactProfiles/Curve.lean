import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the two single-segment trials and one critical upper estimate
to the exact curve at every order. -/

namespace ExactProfiles

open Set

/-- The two global lower tests and the two upper estimates needed for one curve. -/
structure Corner (F : ℝ → ℝ) (top floor slope : ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) F
  decreasing : AntitoneOn F (Ici 0)
  zero : F 0 ≤ top
  critical : F ((top-floor)/slope) ≤ floor
  low : ∀ c, 0 ≤ c → floor ≤ F c
  high : ∀ c, 0 ≤ c → top-slope*c ≤ F c

theorem Corner.formula {F : ℝ → ℝ} {D r s : ℝ} (h : Corner F D r s)
    (hr : r < D) (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c) : F c = max r (D-s*c) := by
  have hd := sub_pos.mpr hr
  let t := (D-r)/s
  have ht : 0 < t := div_pos hd hs
  apply le_antisymm _ (max_le (h.low c hc) (h.high c hc))
  rcases le_total t c with he|he
  · exact (h.decreasing ht.le hc he).trans (h.critical.trans (le_max_left _ _))
  let w := c/t
  have hw : 0 ≤ w := div_nonneg hc ht.le
  have hu : 0 ≤ 1-w := sub_nonneg.mpr ((div_le_one ht).mpr he)
  have hk := h.convex.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from mem_Ici.mpr ht.le)
    hu hw (sub_add_cancel 1 w)
  simp only [smul_eq_mul, mul_zero, zero_add, show w * t = c from div_mul_cancel₀ c ht.ne'] at hk
  have heq : (1-w)*D + w*r = D-s*c := by
    unfold w t
    field_simp
    ring
  refine hk.trans ((add_le_add (mul_le_mul_of_nonneg_left h.zero hu)
    (mul_le_mul_of_nonneg_left h.critical hw)).trans ?_)
  rw [heq]
  exact le_max_right _ _

end ExactProfiles
