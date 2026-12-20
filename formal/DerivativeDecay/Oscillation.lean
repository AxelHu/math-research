import DerivativeDecay.Regular

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} (R : T.Regular s A L e)

namespace Regular

include R

omit [Nonempty J] in
theorem move_summand (C : Cone s A h F) (x y : X) (j : J) (hd : s.d x y ≤ 1) :
    ‖T.p x j • T.M x j (F (T.pre j x)) - T.p y j • T.M y j (F (T.pre j y))‖ ≤
      (L + 3) * s.d x y * (T.p x j * h (T.pre j x) + T.p y j * h (T.pre j y)) := by
  let u := T.M x j (F (T.pre j x))
  let v := T.M y j (F (T.pre j x))
  let w := T.M y j (F (T.pre j y))
  let p := T.p x j
  let q := T.p y j
  let a := h (T.pre j x)
  let b := h (T.pre j y)
  let d := s.d x y
  have hp : 0 < p := T.pos x j
  have hq : 0 < q := T.pos y j
  have ha : 0 < a := C.pos _
  have hb : 0 < b := C.pos _
  have hL := R.lip
  have hd' : 0 ≤ d := s.nn _ _
  have he : e * d ≤ d := mul_le_of_le_one_left hd' R.small.2
  have hq2 : q ≤ 2 * p := by
    have h := R.weight_ratio y x j (by rwa [s.symm])
    rw [s.symm y] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [(R.tiny x y hd).2]) hp.le)
  have h3 : ‖q • v - q • w‖ ≤ d * (2 * (p * a) + q * b) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hq.le]
    unfold v w
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ q * (d * (a + b)) := mul_le_mul_of_nonneg_left
        ((R.pre_osc C x y j hd).trans
          (mul_le_mul_of_nonneg_right he (add_pos ha hb).le)) hq.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hq2 (mul_nonneg hd' ha.le)]
  change ‖p • u - q • w‖ ≤ (L + 3) * d * (p * a + q * b)
  have alt : ‖p • u - p • v‖ ≤ p * (L * d * a) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left ((R.matrix x y j _ hd).trans
      (mul_le_mul_of_nonneg_left (C.bound _) (mul_nonneg hL hd'))) hp.le
  have move : ‖p • v - q • v‖ ≤ d * p * a := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hv : ‖v‖ ≤ a := by
      unfold v
      rw [LinearIsometryEquiv.norm_map]
      exact C.bound _
    exact mul_le_mul ((R.weight x y j hd).trans
      (mul_le_mul_of_nonneg_right he hp.le)) hv (norm_nonneg v) (mul_nonneg hd' hp.le)
  have spare : 0 ≤ (L + 2) * d * (q * b) := by positivity
  linarith only [alt, move, h3, spare,
    norm_sub_le_norm_sub_add_norm_sub (p • u) (p • v) (q • w),
    norm_sub_le_norm_sub_add_norm_sub (p • v) (q • v) (q • w)]

theorem twist_osc (C : Cone s A h F) (x y : X) (hd : s.d x y ≤ 1) :
    ‖T.twist F x - T.twist F y‖ ≤
      (L + 3) * s.d x y * (T.rms h x + T.rms h y) := by
  have hn := R.lip
  have hd' := s.nn x y
  unfold twist
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖T.p x j • T.M x j (F (T.pre j x)) -
        T.p y j • T.M y j (F (T.pre j y))‖ := norm_sum_le _ _
    _ ≤ (L + 3) * s.d x y * (T.average h x + T.average h y) := by
      rw [average, average, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => R.move_summand C x y j hd
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (T.average_le_rms C.pos x) (T.average_le_rms C.pos y)) (by positivity)

end Regular

end Block

end
end DerivativeDecay
