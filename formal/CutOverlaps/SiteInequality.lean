import CutOverlaps.SiteWitness

/-! Transfer the one-sided distance threshold to a dyadic
window that may be up to a factor of two larger. -/

noncomputable section
namespace CutOverlaps.Guarded
open Components Angles Phase TestGeometry

variable {x h y C V f e t p : ℝ} {L n : ℕ}

theorem separated (slack : 4*period n ≤ e) (low : period (L*n) < h)
    (far : h*e/4 ≤ y) : period ((L+1)*n) ≤ y := by
  rw [add_mul,one_mul,period_add]
  have high := mul_le_mul low.le slack (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 4) (period_pos _).le) ((period_pos _).trans low).le
  linarith only [high,far]

theorem rescaled (pc : 0 < C) (pv : 0 ≤ V) (ph : 0 ≤ h) (pt : 0 ≤ t)
    (factor : p ≤ 2*(V*h)) (slack : 8*C*t ≤ e)
    (far : h*e/4 ≤ y) (lower : y ≤ C*f) : p*t ≤ V*f := by
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right factor pt) pc.le
  have b := mul_le_mul_of_nonneg_left slack (mul_nonneg pv ph)
  have c := mul_le_mul_of_nonneg_left (far.trans lower) pv
  apply le_of_mul_le_mul_left _ pc
  linarith only [a,b,c]

theorem identity {M : ℝ} (big : 1 ≤ M) (nn : 0 ≤ x) :
    Comparable (M*(M+1)) x x := by
  have high := one_le_mul_of_one_le_of_one_le big (show 1 ≤ M+1 by linarith)
  have le := le_mul_of_one_le_left nn high
  exact ⟨zero_le_one.trans high,nn,nn,le,le⟩

end CutOverlaps.Guarded
