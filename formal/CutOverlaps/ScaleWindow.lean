import CutOverlaps.WholeScale
import CutOverlaps.GridErrors
import CutOverlaps.AmplitudeBound
import CutOverlaps.ScaledTest

/-! The data for one spatial test, before choosing any of the
terminal words. All estimates use the same base point. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase Amplitude

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {Z : Set 𝕜} {n l j k L M : ℕ} {x y : 𝕜} {V C t : ℝ}
    {d : Distortion.Data g Z} {W : Word A n} {F : 𝕜 → 𝕜}

structure Constants (d : Distortion.Data g Z) (C : ℝ) : Prop where
  big : 1 ≤ C
  outer : outerCost d ≤ C
  whole : wholeCost d ≤ C
  spatial : d.maximum * wholeCost d ≤ C
  loss : d.loss ≤ C

structure Window (d : Distortion.Data g Z) (x : 𝕜) (W : Word A n) (F : 𝕜 → 𝕜)
    (V C t : ℝ) (j L k M : ℕ) : Prop where
  constants : Constants d C
  mem : x ∈ Z
  outer : ∀ z ∈ Z, Comparable (outerCost d) (V*‖deriv (product g W) z‖) 1
  estimates : Estimates Z x F C
  pos : 0 ≤ V
  high : V ≤ 2^k
  early : 2*L ≤ j
  fine : 2*j+k ≤ M
  thin : t ≤ 1
  small : 4*C*period L ≤ 1
  bottom : period j * tolerance (t*L) ≤ V*‖F x‖
  top : V*‖F x‖ ≤ period j

namespace Window

variable (h : Window d x W F V C t j L k M)

include h in
theorem inverse (hy : y ∈ Z) :
    1 ≤ C*(V*‖deriv (product g W) y‖) := ((h.outer y hy).mono h.constants.outer).lower

include h in
theorem center {v : ℕ} (le : v ≤ j) :
    period (j-v)*tolerance (t*L) ≤ ‖(2:𝕜)^v‖*V*‖F x‖ ∧
      ‖(2:𝕜)^v‖*V*‖F x‖ ≤ period (j-v) := by
  rw [norm_pow,show ‖(2:𝕜)‖ = 2 by norm_num]
  apply scaled_gap le (le_refl (t*L)) _ h.top
  rw [Grid.tolerance_add]
  exact h.bottom

include h in
theorem shifted {v : ℕ} (le : v ≤ j) (hy : y ∈ Z) :
    period (j-v)*tolerance (t*L) ≤ C*(‖(2:𝕜)^v‖*V*‖F y‖) ∧
      ‖(2:𝕜)^v‖*V*‖F y‖ ≤ C*period (j-v) := by
  have q := h.center le
  have nn := zero_le_one.trans h.constants.big
  have p := mul_nonneg (norm_nonneg ((2:𝕜)^v)) h.pos
  constructor
  · rw [mul_left_comm C]
    exact q.1.trans (mul_le_mul_of_nonneg_left (h.estimates.lower y hy) p)
  exact (mul_le_mul_of_nonneg_left (h.estimates.upper y hy) p).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left q.2 nn))

include h in
theorem error {v : ℕ} (le : v ≤ j) {e : ℝ} (acc : e ≤ 2*period M) :
    ‖(2:𝕜)^v‖*V*e ≤ period (j-v)*period L ∧
      2*C*(‖(2:𝕜)^v‖*V*e) ≤ period (j-v)*tolerance (t*L) := by
  rw [norm_pow,show ‖(2:𝕜)‖ = 2 by norm_num]
  exact pay_error h.constants.big h.thin h.early h.small
    (scale_error le h.pos h.high h.fine acc)

end Window
end CutOverlaps.TestGeometry
