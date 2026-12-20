import ThreeIndicators.Priorities

/-! The explicit priority bound is the sum of the three stages. -/

noncomputable section
namespace ThreeIndicators

variable {x y z s l a b c : ℝ}

theorem block_identity (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : l^2 = x^2+y^2+z^2) (hA : a^2 = y^2+z^2)
    (hB : b^2 = z^2+x^2) (hC : c^2 = x^2+y^2) :
    block s x y z l a b c = s*x/l^2 + mid s x (y+z) (a^2) l a / l^2 +
      late s x y z (b^2) (c^2) l b c := by
  rw [block,first_identity hx hs hl,
    second_identity hx hy hz hs hl ha (by linarith only [he,hA]),
    last_identity hx hy hz hs hl hb hc he hB hC]

theorem pairRoot_pos (hx : 0 < x) (hy : 0 < y) : 0 < pairRoot x y := by
  unfold pairRoot
  positivity

theorem tripleRoot_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < tripleRoot x y z := by
  unfold tripleRoot
  positivity

theorem pairRoot_sq (x y : ℝ) : (pairRoot x y)^2 = x^2+y^2 :=
  Real.sq_sqrt (by positivity)

theorem tripleRoot_sq (x y z : ℝ) : (tripleRoot x y z)^2 = x^2+y^2+z^2 :=
  Real.sq_sqrt (by positivity)

theorem clock_eq (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clock x y z = stageBound x y z := by
  have hs := add_pos (add_pos hx hy) hz
  have hl := tripleRoot_pos hx hy hz
  have ha := pairRoot_pos hy hz
  have hb := pairRoot_pos hz hx
  have hc := pairRoot_pos hx hy
  have he := tripleRoot_sq x y z
  have hA := pairRoot_sq y z
  have hB := pairRoot_sq z x
  have hC := pairRoot_sq x y
  unfold clock stageBound stages
  dsimp only
  rw [block_identity hx hy hz hs hl ha hb hc he hA hB hC,
    block_identity hy hz hx hs hl hb hc ha (by linarith only [he]) hB hC hA,
    block_identity hz hx hy hs hl hc ha hb (by linarith only [he]) hC hA hB,
    he,hA,hB,hC]
  ring

end ThreeIndicators
