import SeparatedIndicators.Step

/-!
The endpoint of a fitted prefix. Here A is t^(s-1), and E, W are
the defect and weight sums of the candidate prefix. The second
identity converts the exact comparison to the variable n/H.
-/

noncomputable section
namespace SeparatedIndicators.Window

theorem join_iff {t A W : ℝ} (ht : 0 < t) (ha : 0 < A) (hw : 0 < W)
    (y E : ℝ) :
    (1+t)/(1+t*A)-E/W ≤ y/A ↔
      1-y ≤ (1-A)/(1+t*A)+A*E/W := by
  rw [le_div_iff₀ ha]
  have hid : ((1+t)/(1+t*A)-E/W)*A = 1-((1-A)/(1+t*A)+A*E/W) := by
    field_simp
    ring
  rw [hid]
  constructor <;> intro h <;> linarith only [h]

theorem join_expansion (n H m r g : ℝ) (hh : 0 < H) :
    n*(n/H-1)+g/4*(n/H)^2-(m-1+3*r*n/H) =
      (n-H-m+1-3*r+g/4) + ((n-H)+g/4*(n/H+1)-3*r)*(n/H-1) := by
  field_simp
  ring

theorem width_difference (x m c d b : ℝ) :
    (b*x+m+d)-((b-1)*x+m+c) = x+(d-c) := by
  ring

theorem even_interval (s : ℝ) (hs : 1 < s) :
    (1:ℝ)/(2*(s-1)^2) * (s-1) = (1:ℝ)/(2*(s-1)) := by
  have hp := sub_pos.mpr hs
  field_simp

end SeparatedIndicators.Window
