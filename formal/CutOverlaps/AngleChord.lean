import CutOverlaps.SlopeReading
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! On each of the two half-circles, the principal argument
is Lipschitz in the Euclidean chord. The partition of charts is
used only inside a counting argument. -/

noncomputable section
open scoped Real
namespace CutOverlaps.Angles

def side (z : ℂ) := decide (0 ≤ z.arg)

theorem side_gap {z w : ℂ} (same : side z = side w) : |z.arg-w.arg| ≤ π := by
  obtain ⟨lz,hz⟩ := abs_le.mp (Complex.abs_arg_le_pi z)
  obtain ⟨lw,hw⟩ := abs_le.mp (Complex.abs_arg_le_pi w)
  have h : 0 ≤ z.arg ↔ 0 ≤ w.arg := by simpa [side] using same
  by_cases a : 0 ≤ z.arg
  · have b := h.mp a
    exact abs_le.mpr ⟨by linarith only [a,hw],by linarith only [b,hz]⟩
  have b := mt h.mpr a
  exact abs_le.mpr ⟨by linarith only [lz,b],by linarith only [lw,a]⟩

def ray (a : ℝ) := Complex.exp (a*Complex.I)

theorem chord {a b : ℝ} (small : |a-b| ≤ π) :
    |a-b| ≤ 2 * ‖ray a - ray b‖ := by
  have diff : ray a - ray b =
      (Complex.exp (Complex.I*(↑(a-b):ℂ))-1)*ray b := by
    unfold ray
    rw [sub_mul,one_mul,←Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  have half : |(a-b)/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right small (by norm_num)
  have low : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have lower := (mul_le_mul_of_nonneg_right low (abs_nonneg ((a-b)/2))).trans
    (Real.mul_abs_le_abs_sin half)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at lower
  rw [diff,norm_mul,ray,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [lower]

theorem circle_distance (z w : ℂ) :
    ‖z‖ * ‖ray z.arg - ray w.arg‖ ≤ 2*‖z-w‖ := by
  have eq : (‖z‖:ℂ)*(ray z.arg-ray w.arg) =
      (z-w) + ((‖w‖:ℂ)-‖z‖)*ray w.arg := by
    unfold ray
    rw [mul_sub,sub_mul,Complex.norm_mul_exp_arg_mul_I,Complex.norm_mul_exp_arg_mul_I]
    ring
  have r := norm_sub_norm_le w z
  rw [norm_sub_rev] at r
  have a : ‖(‖w‖:ℂ)-‖z‖‖ ≤ ‖z-w‖ := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [norm_sub_norm_le z w],r⟩
  have nr : ‖ray w.arg‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have b := norm_add_le (z-w) (((‖w‖:ℂ)-‖z‖)*ray w.arg)
  rw [←eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),
    norm_mul,nr,mul_one] at b
  exact b.trans (by linarith only [a])

theorem arg_lipschitz {R : ℝ} (nn : 0 ≤ R) {z w : ℂ} (lo : 1 ≤ R*‖z‖)
    (same : side z = side w) : |z.arg-w.arg| ≤ 4*R*‖z-w‖ := by
  have base := mul_le_mul_of_nonneg_left (circle_distance z w) nn
  have aux := mul_le_mul_of_nonneg_right lo (norm_nonneg (ray z.arg - ray w.arg))
  exact (chord (side_gap same)).trans (by linarith only [base,aux])

theorem arg_scale (z : ℂ) (v : ℕ) : Complex.arg ((2:ℂ)^v*z) = z.arg := by
  simpa using Complex.arg_real_mul z (show 0 < (2:ℝ)^v by positivity)

end CutOverlaps.Angles
