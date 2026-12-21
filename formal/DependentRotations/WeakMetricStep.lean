import DependentRotations.WeakMinShift

/-!
# Metric lifting at the scale of each prescribed increment
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single

variable {K : Type*} [Group K] {H : Subgroup K} {d : K → K → ℝ}

def freeDist (d : K → K → ℝ) (p q : H × H) : ℝ :=
  d p.1.val q.1.val + d p.2.val q.2.val

def imagePair (a b : H) (p : H × H) : H := moves a b p.1 p.2

theorem free_triangle (hd : BracketDistance d) (p q z : H × H) :
    freeDist d p z ≤ freeDist d p q + freeDist d q z := by
  unfold freeDist
  linarith [hd.triangle p.1.val q.1.val z.1.val, hd.triangle p.2.val q.2.val z.2.val]

theorem free_diag (hd : BracketDistance d) (p : H × H) : freeDist d p p = 0 := by
  simp [freeDist, hd.diag]

/-- The image of each small ball around a nearby base point contains
a ball with radius proportional to its own radius times the scale. -/
def LiftsAt (d : K → K → ℝ) (a b : H) (s C η : ℝ) : Prop :=
  ∀ (p : H × H) (x : H), freeDist d p 1 ≤ η →
    d (imagePair a b p).val x.val ≤ η * s →
    ∃ q : H × H, imagePair a b q = x ∧
      freeDist d q p ≤ (C / s) * d (imagePair a b p).val x.val

theorem price_bound_at {r l s η z y : ℝ} (hr : 0 ≤ r) (hl : 0 < l) (hs : 0 < s)
    (hy : 0 ≤ y) (hη : η ≤ l ^ 2 / 2) (hη' : η ≤ l)
    (hm : r + l * s * y ≤ z) (hz : z ≤ η * s) :
    r ≤ l * s ∧ y ≤ l / 2 ∧ y ≤ (l⁻¹ / s) * z := by
  have hp := mul_pos hl hs
  have he : l * s * y ≤ z := (le_add_of_nonneg_left hr).trans hm
  refine ⟨?_, ?_, ?_⟩
  · apply (le_add_of_nonneg_right (mul_nonneg hp.le hy)).trans
    exact (hm.trans hz).trans (mul_le_mul_of_nonneg_right hη' hs.le)
  · apply le_of_mul_le_mul_left _ hp
    apply ((he.trans hz).trans (mul_le_mul_of_nonneg_right hη hs.le)).trans
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ hp
    apply he.trans_eq
    field_simp

end DependentRotations.Mixing.Two
