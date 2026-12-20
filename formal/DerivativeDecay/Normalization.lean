import DerivativeDecay.Oscillation

/-!
# Transport after normalizing the vector

The factor controlling the variation is proportional to the prefix
contraction and the relative weight variation. It is independent of the
smallest atom of the word distribution.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype J] [Nonempty J] in
private theorem normalize_ordered {x y : E} {a b U V t : ℝ}
    (ht : 0 ≤ t) (hU : 0 < U) (hV : 0 < V) (hv : V ≤ U)
    (hr : U ≤ (1 + 4 * t) * V)
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) (hxy : ‖x - y‖ ≤ t * (a + b)) :
    ‖U⁻¹ • x - V⁻¹ • y‖ ≤ 5 * t * (a / U + b / V) := by
  have ha' := (norm_nonneg x).trans ha
  have hb' := (norm_nonneg y).trans hb
  have h1 : ‖U⁻¹ • x - U⁻¹ • y‖ ≤ t * (a / U + b / V) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hU.le), inv_mul_eq_div]
    calc
      _ ≤ t * (a + b) / U := div_le_div_of_nonneg_right hxy hU.le
      _ = t * (a / U + b / U) := by rw [mul_div_assoc, add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_left hb' hV hv)) ht
  have h2 : ‖U⁻¹ • y - V⁻¹ • y‖ ≤ 4 * t * (b / V) := by
    rw [norm_sub_rev, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hU hV).mpr hv))]
    have hdiff : V⁻¹ - U⁻¹ ≤ 4 * t / V := by
      field_simp
      nlinarith
    exact (mul_le_mul hdiff hb (norm_nonneg _)
      (div_nonneg (by linarith) hV.le)).trans_eq (by ring)
  have hp : 0 ≤ t * (a / U) := mul_nonneg ht (div_nonneg ha' hU.le)
  linarith only [hp, h1, h2,
    norm_sub_le_norm_sub_add_norm_sub (U⁻¹ • x) (U⁻¹ • y) (V⁻¹ • y)]

omit [Fintype J] [Nonempty J] in
theorem normalize_close {x y : E} {a b U V t : ℝ}
    (ht : 0 ≤ t) (hU : 0 < U) (hV : 0 < V)
    (hr : U ≤ (1 + 4 * t) * V) (hs : V ≤ (1 + 4 * t) * U)
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) (hxy : ‖x - y‖ ≤ t * (a + b)) :
    ‖U⁻¹ • x - V⁻¹ • y‖ ≤ 5 * t * (a / U + b / V) := by
  rcases le_total V U with h|h
  · exact normalize_ordered ht hU hV h hr ha hb hxy
  · rw [norm_sub_rev, add_comm]
    exact normalize_ordered ht hV hU h hs hb ha (by rwa [norm_sub_rev, add_comm])

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} (R : T.Regular s A L e)

namespace Regular

include R

def comparison (C : Cone s A h F) (x y : X) (hd : s.d x y ≤ 1) :
    Comparison (T.row C.pos C.bound x) (T.row C.pos C.bound y) (5 * e) where
  U := T.relative x y
  close := by
    intro j
    simp only [row, map_smul, relative_apply]
    rw [← map_smul (T.M y j), ← map_smul (T.M y j), ← map_sub,
      LinearIsometryEquiv.norm_map]
    have rx := R.rms_ratio C x y hd
    have ry := R.rms_ratio C y x (by rwa [s.symm])
    rw [s.symm y] at ry
    have base := normalize_close (R.tiny x y hd).1 (T.rms_pos C.pos x)
      (T.rms_pos C.pos y) rx ry (C.bound _) (C.bound _) (R.pre_osc C x y j hd)
    exact base.trans (mul_le_mul_of_nonneg_right (by
      linarith [mul_le_of_le_one_right R.small.1 hd])
      (add_nonneg (div_nonneg (C.pos _).le (T.rms_pos C.pos x).le)
        (div_nonneg (C.pos _).le (T.rms_pos C.pos y).le)))

end Regular

end Block

end
end DerivativeDecay
