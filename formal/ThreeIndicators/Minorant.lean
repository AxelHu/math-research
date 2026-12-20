import ThreeIndicators.UpperRoots

/-! The upper root replacement yields the lower comparison. -/

noncomputable section
namespace ThreeIndicators

variable {x y z s l l' : ℝ}

theorem mid_lower (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (hll : l ≤ l') :
    mid s x (y+z) (y^2+z^2) l' (pairHigh y z) ≤
      mid s x (y+z) (y^2+z^2) l (pairRoot y z) := by
  have := pairRoot_pos hy hz
  unfold mid
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add hll (pair_high_bound hy hz)) 2)
    (by positivity)

theorem late_lower (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (hll : l ≤ l') (hL : 2*l' ≤ 3*tripleRoot x y z) :
    late s x y z (z^2+x^2) (x^2+y^2) l' (pairHigh z x) (pairHigh x y) ≤
      late s x y z (z^2+x^2) (x^2+y^2) l (pairRoot z x) (pairRoot x y) := by
  have ha := pairRoot_pos hz hx
  have hb := pairRoot_pos hx hy
  have hA : x ≤ pairRoot z x := by
    rw [← sq_le_sq₀ hx.le ha.le,pairRoot_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hB : x ≤ pairRoot x y := by
    rw [← sq_le_sq₀ hx.le hb.le,pairRoot_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hn := pair_sum_bound hx hy hz
  have ha' := pair_high_bound hz hx
  have hb' := pair_high_bound hx hy
  have h := phi_comparison hx ha hb hl (by linarith) (by linarith) (by linarith) ha' hb' hll
  unfold late
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (phi_positive hx (ha.trans_le ha') (hb.trans_le hb') (hl.trans_le hll)).le h 2)
      (by positivity)

theorem minorant_le_clock (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    minorant x y z ≤ clock x y z := by
  have hl := tripleRoot_pos hx hy hz
  obtain ⟨hll,hL⟩ := triple_high_bounds hx hy hz
  have hs := add_pos (add_pos hx hy) hz
  have ey : tripleRoot y z x = tripleRoot x y z := by unfold tripleRoot; congr 1; ring
  have ez : tripleRoot z x y = tripleRoot x y z := by unfold tripleRoot; congr 1; ring
  rw [clock_eq hx hy hz]
  unfold minorant stageBound stages
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add le_rfl (mid_lower hx hy hz hs hl hll))
      (mid_lower hy hz hx hs hl hll)) (mid_lower hz hx hy hs hl hll)) (by positivity))
    (add_le_add (add_le_add (late_lower hx hy hz hs hl hll hL)
      (late_lower hy hz hx hs hl hll (by rwa [ey])))
      (late_lower hz hx hy hs hl hll (by rwa [ez])))

end ThreeIndicators
