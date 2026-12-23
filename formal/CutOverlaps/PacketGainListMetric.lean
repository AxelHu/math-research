import CutOverlaps.PacketGainListWord

/-! Error estimates with a relative budget. The gap is measured
in units of the proposed derivative. No division by a possibly
tiny word scale appears in the resulting list count. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {P G : ℝ → ℝ}
    (d : Distortion.Data f Line.segment) {y z : ℝ}

variable {a b h u t D C W δ : ℝ}

theorem radial_close (scale : 0 < u) (nn : 0 ≤ W) (left : u ≤ W*a)
    (right : u ≤ W*b) (near : dist a b ≤ u*δ) :
    |radial a-radial b| ≤ 2*W*δ := by
  have pos := pos_of_mul_pos_right (scale.trans_le left) nn
  have pos' := pos_of_mul_pos_right (scale.trans_le right) nn
  have ok (v : ℝ) (hv : 0 < v) (high : u ≤ W*v) : 1 ≤ W/u * ‖v‖ := by
    rw [Real.norm_eq_abs,abs_of_pos hv,div_mul_eq_mul_div,le_div_iff₀ scale,one_mul]
    exact high
  have lip := radial_lipschitz (div_nonneg nn scale.le) (ok a pos left) (ok b pos' right)
  rw [← dist_eq_norm] at lip
  refine lip.trans ((mul_le_mul_of_nonneg_left near (by positivity)).trans_eq ?_)
  field_simp

theorem close_secants (pos : 0 < a) (high : δ ≤ 1/2) (near : dist a b ≤ a*δ) :
    a ≤ 2*b ∧ b ≤ 2*a ∧ |radial a-radial b| ≤ 4*δ := by
  have half : |a-b| ≤ a*(1/2) :=
    (Real.dist_eq _ _).symm.le.trans (near.trans (mul_le_mul_of_nonneg_left high pos.le))
  have low : a ≤ 2*b := by linarith only [(abs_le.mp half).2]
  refine ⟨low,by linarith only [(abs_le.mp half).1,pos],?_⟩
  rw [show (4:ℝ) = 2*2 by norm_num]
  exact radial_close pos (by norm_num) (by linarith only [pos]) low near

theorem secant_bounds (ph : 0 < h) (pu : 0 < u) (pd : 0 ≤ D) (pw : 0 ≤ W)
    (lower : h*u ≤ W*a) (upper : a ≤ C*h*u)
    (high : δ ≤ 1/2) (near : dist a b ≤ a*δ)
    (scale : b ≤ D*h*t ∧ h*t ≤ D*b) :
    0 < b ∧ u ≤ 2*W*D*t ∧ t ≤ 2*D*C*u ∧ |radial a-radial b| ≤ 4*δ := by
  have pa := pos_of_mul_pos_right ((mul_pos ph pu).trans_le lower) pw
  obtain ⟨small,big,cost⟩ := close_secants pa high near
  refine ⟨by linarith only [pa,small],?_,?_,cost⟩
  · apply le_of_mul_le_mul_left _ ph
    exact lower.trans ((mul_le_mul_of_nonneg_left (small.trans
      (mul_le_mul_of_nonneg_left scale.1 (by norm_num))) pw).trans_eq (by ring))
  apply le_of_mul_le_mul_left _ ph
  exact scale.2.trans ((mul_le_mul_of_nonneg_left (big.trans
    (mul_le_mul_of_nonneg_left upper (by norm_num))) pd).trans_eq (by ring))

end DistinctPressure.PacketGain.Probe
