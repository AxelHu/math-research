import ThreeIndicators.Expectation
import ThreeIndicators.Global

/-! The quantitative inequality for all seven masses, with an arbitrary
upper bound on the six priority costs. -/

noncomputable section
namespace ThreeIndicators

variable {x y z D : ℝ} {m : Masses}

theorem finite_bound (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hd : 0 < D) (h : assignmentBound D x y z m) :
    (score x y z m)^2 / D ≤ gain - chi * penalty x y z := by
  have hy := hz.trans_le hyz
  exact le_trans ((div_le_iff₀ hd).mpr (score_le_clock (hy.trans_le hxy) hy hz hd h))
    (clock_bound hz hyz hxy)

theorem finite_strict (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) (hne : z < x)
    (hd : 0 < D) (h : assignmentBound D x y z m) :
    (score x y z m)^2 / D < gain - chi * penalty x y z := by
  have hy := hz.trans_le hyz
  exact lt_of_le_of_lt ((div_le_iff₀ hd).mpr (score_le_clock (hy.trans_le hxy) hy hz hd h))
    (clock_strict hz hyz hxy hne)

theorem penalty_nonnegative (x y z : ℝ) : 0 ≤ penalty x y z := by
  unfold penalty
  dsimp
  nlinarith [sq_nonneg (1-y/x),sq_nonneg (1-z/y),sq_nonneg ((1-y/x)+(1-z/y))]

theorem sharp_global_bound (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hd : 0 < D) (h : assignmentBound D x y z m) :
    (score x y z m)^2 / D ≤ gain := by
  exact (finite_bound hz hyz hxy hd h).trans
    (sub_le_self _ (mul_nonneg (by linarith only [chi_lb]) (penalty_nonnegative x y z)))

theorem equal_forced (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hd : 0 < D) (h : assignmentBound D x y z m) (he : (score x y z m)^2 / D = gain) :
    x = y ∧ y = z := by
  have hx : x ≤ z := by
    by_contra! hn
    have hb := finite_strict hz hyz hxy hn hd h
    have hq := mul_nonneg (show 0 ≤ chi by linarith only [chi_lb]) (penalty_nonnegative x y z)
    linarith only [he,hb,hq]
  exact ⟨le_antisymm (hx.trans hyz) hxy,le_antisymm (hxy.trans hx) hyz⟩

end ThreeIndicators
