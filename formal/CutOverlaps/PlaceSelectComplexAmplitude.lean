import CutOverlaps.PlaceSelectComplexAvoid
import CutOverlaps.PlaceSelectComplexTurn

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {t : ℂ} {Z B : Mat}

def middle (B Z : Mat) (t : ℂ) (i : ℕ) : Mat := down t i Z * B

def off (Z : Mat) : Prop := Z 1 0 ≠ 0 ∨ Z 0 1 ≠ 0

def bottom (Z : Mat) : Prop := Z 1 0 ≠ 0 ∨ Z 1 1 ≠ 0

theorem bottom_of_det (h : Z.det ≠ 0) : bottom Z := by
  unfold bottom
  by_contra! z
  exact h (by rw [det_fin_two,z.1,z.2,mul_zero,mul_zero,sub_self])

theorem fixed_ample (large : 1 < ‖t‖) (b : ∀ i j, B i j ≠ 0) (z : off Z) :
    Ample fun i => fixed B (middle B Z t i) := by
  let c := Z 0 0*B 0 0*B 0 0 + Z 1 1*B 1 1*B 1 1
  let d := Z 1 0*B 0 1*B 1 1
  let e := Z 0 1*B 1 0*B 0 0
  have eq : (fun i => fixed B (middle B Z t i)) = wave t c d e := by
    funext i
    simp only [fixed,middle,mul_entry,wave,c,d,e]
    simp [down]
    ring
  rw [eq]
  apply sparse large
  right
  exact z.imp (fun h => mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _))
    (fun h => mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _))

theorem rising_ample (large : 1 < ‖t‖) (b : ∀ i j, B i j ≠ 0) (z : bottom Z) :
    Ample fun i => rising B (middle B Z t i) := by
  let c := Z 1 1*B 1 0*B 0 1
  let d := Z 1 0*B 0 0*B 0 1
  have eq : (fun i => rising B (middle B Z t i)) = wave t c d 0 := by
    funext i
    simp only [rising,middle,mul_entry,wave,c,d]
    simp [down]
    ring
  rw [eq]
  apply sparse large
  rcases z with h|h
  · exact .inr (.inl (mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _)))
  exact .inl (mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _))

theorem falling_ample (large : 1 < ‖t‖) (b : ∀ i j, B i j ≠ 0)
    (z : Z 0 0 ≠ 0 ∨ Z 0 1 ≠ 0) :
    Ample fun i => falling B (middle B Z t i) := by
  let c := Z 0 0*B 0 1*B 1 0
  let d := Z 0 1*B 1 1*B 1 0
  have eq : (fun i => falling B (middle B Z t i)) = wave t c 0 d := by
    funext i
    simp only [falling,middle,mul_entry,wave,c,d]
    simp [down]
    ring
  rw [eq]
  apply sparse large
  rcases z with h|h
  · exact .inl (mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _))
  exact .inr (.inr (mul_ne_zero (mul_ne_zero h (b _ _)) (b _ _)))

end Twist

end CutOverlaps.PlaceSelect
