import CutOverlaps.HistoryPlaneSignal

/-! A short integral approximation in a transverse planar frame.
All constants are uniform in the common scale. -/

namespace CutOverlaps.PlaneGain
open Step

private theorem area_bound (x y : ℂ) : |detPlane x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have aux {p q : ℝ} (a : |p| ≤ ‖x‖) (b : |q| ≤ ‖y‖) : |p*q| ≤ ‖x‖*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul a b (abs_nonneg _) (norm_nonneg _)
  unfold detPlane
  rw [mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (aux (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
    (aux (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)))

private theorem cramer {u v : ℂ} (nz : detPlane u v ≠ 0) (z : ℂ) :
    z = ((detPlane z v / detPlane u v : ℝ) : ℂ) * u +
      ((detPlane u z / detPlane u v : ℝ) : ℂ) * v := by
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero] <;>
    field_simp <;> unfold detPlane <;> ring

private theorem rounded (x : ℝ) (u : ℂ) :
    ‖(x:ℂ)*u-(⌊x⌋:ℂ)*u‖ ≤ ‖u‖ ∧ (↑|⌊x⌋|:ℝ) ≤ |x| + 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  have near : |x-(⌊x⌋:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩
  constructor
  · rw [← sub_mul,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) near
  · rw [Int.cast_abs,abs_le]
    constructor <;> linarith only [a,b,le_abs_self x,neg_le_abs x]

theorem lattice {u v z : ℂ} {s a h d : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hs : 0 < s) (hd : 0 < d) (area : a*s^2 ≤ |Step.detPlane u v|)
    (hu : ‖u‖ ≤ h*s) (hv : ‖v‖ ≤ h*s) (hz : ‖z‖ ≤ d) :
    ∃ i j : ℤ, ‖z-((i:ℂ)*u+(j:ℂ)*v)‖ ≤ 2*h*s ∧
      (↑|i|:ℝ)+(↑|j|:ℝ) ≤ 4*h*d/(a*s)+2 := by
  have live := (by positivity : 0 < a*s^2).trans_le area
  let x := detPlane z v / detPlane u v
  let y := detPlane u z / detPlane u v
  have upper {t : ℝ} (bound : |t| ≤ 2 * d * (h*s)) :
      |t / detPlane u v| ≤ 2*h*d/(a*s) := by
    rw [abs_div]
    calc
      _ ≤ 2*d*(h*s)/(a*s^2) := (div_le_div_of_nonneg_right bound live.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) area)
      _ = _ := by field_simp
  have bx : |x| ≤ 2*h*d/(a*s) := upper ((area_bound z v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hv (norm_nonneg _) (by positivity)))
  have by' : |y| ≤ 2*h*d/(a*s) := by
    apply upper
    rw [mul_right_comm 2 d]
    exact (area_bound u z).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hz (norm_nonneg _) (by positivity))
  refine ⟨⌊x⌋,⌊y⌋,?_,?_⟩
  · have exact_sum : z = (x:ℂ)*u+(y:ℂ)*v := cramer (abs_pos.mp live) z
    calc
      _ = ‖((x:ℂ)*u-(⌊x⌋:ℂ)*u) + ((y:ℂ)*v-(⌊y⌋:ℂ)*v)‖ := by
        rw [exact_sum,add_sub_add_comm]
      _ ≤ ‖u‖ + ‖v‖ := (norm_add_le _ _).trans (add_le_add (rounded x u).1 (rounded y v).1)
      _ ≤ _ := by rw [mul_assoc,two_mul]; exact add_le_add hu hv
  · rw [show 4*h*d/(a*s) = 2*(2*h*d/(a*s)) by ring]
    linarith only [(rounded x u).2,(rounded y v).2,bx,by']

end CutOverlaps.PlaneGain
