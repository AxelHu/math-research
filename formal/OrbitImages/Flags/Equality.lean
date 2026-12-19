import OrbitImages.Flags.Interpolation

/-! Equality in the interpolation bound forces contact at every
endpoint of positive weight. Includes degenerate and one-sided endpoints. -/

open OrbitImages.ConnectedRank

namespace OrbitFlags

variable {a b k d t x y : ℝ}

theorem affine_interp (ha : a ≤ k) (hb : k ≤ b)
    (hx : x = d + t * (a-k)) (hy : y = d + t * (b-k)) :
    interp k a b x y = d := by
  rw [hx,hy,interp]
  have he := (weights ha hb).2.2
  linarith [congrArg (fun z => t*z) he]

theorem tight_points (ha : a ≤ k) (hb : k ≤ b)
    (hx : x ≤ d + t * (a-k)) (hy : y ≤ d + t * (b-k))
    (he : interp k a b x y = d) :
    (a = k ∧ x = d + t * (a-k)) ∨ (b = k ∧ y = d + t * (b-k)) ∨
      (x = d + t * (a-k) ∧ y = d + t * (b-k)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    exact Or.inl ⟨rfl,by simpa [interp,fraction] using he⟩
  have hne := (h.trans_le hb).ne
  rcases hb.eq_or_lt with h'|h'
  · subst b
    have hq : fraction k a k = 1 := by
      simp [fraction,hne,sub_ne_zero.mpr h.ne']
    exact Or.inr (Or.inl ⟨rfl, by simpa [interp,hq] using he⟩)
  let q := fraction k a b
  have hq : 0 < q := by
    simp only [q,fraction,if_neg hne]
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans h'))
  have hq' : 0 < 1 - q := by
    simp only [q,fraction,if_neg hne]
    exact sub_pos.mpr ((div_lt_one (sub_pos.mpr (h.trans h'))).mpr (by linarith))
  have ideal := affine_interp ha hb (rfl : d+t*(a-k) = _) (rfl : d+t*(b-k) = _)
  change (1-q)*x + q*y = d at he
  change (1-q)*(d+t*(a-k)) + q*(d+t*(b-k)) = d at ideal
  right
  right
  constructor
  · apply (mul_right_inj' hq'.ne').mp
    linarith [mul_le_mul_of_nonneg_left hy hq.le, mul_le_mul_of_nonneg_left hx hq'.le]
  · apply (mul_right_inj' hq.ne').mp
    linarith [mul_le_mul_of_nonneg_left hy hq.le, mul_le_mul_of_nonneg_left hx hq'.le]

end OrbitFlags
