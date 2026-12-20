import ThreeIndicators.Roots
import ThreeIndicators.KernelOrder

/-! Comparison of the stage bound with its rational upper bound. -/

noncomputable section
namespace ThreeIndicators

def pairRoot (x y : ℝ) := Real.sqrt (x^2+y^2)
def tripleRoot (x y z : ℝ) := Real.sqrt (x^2+y^2+z^2)

def stageBound (x y z : ℝ) :=
  stages x y z (x+y+z) (x^2+y^2+z^2) (y^2+z^2) (z^2+x^2) (x^2+y^2)
    (tripleRoot x y z) (pairRoot y z) (pairRoot z x) (pairRoot x y)

variable {x y z s l l' : ℝ}

theorem mid_comparison (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (hll : l ≤ l') :
    mid s x (y+z) (y^2+z^2) l' (pairRoot y z) ≤
      mid s x (y+z) (y^2+z^2) l (pairApprox y z) := by
  obtain ⟨ha,hb⟩ := pair_bounds hy hz
  have hp : 0 < pairApprox y z := by linarith
  unfold mid pairRoot
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add hll hb) 2) (by positivity)

theorem late_comparison (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hl : 0 < l) (hll : l ≤ l') (hL : l' ≤ x+y+z) :
    late s x y z (z^2+x^2) (x^2+y^2) l' (pairRoot z x) (pairRoot x y) ≤
      late s x y z (z^2+x^2) (x^2+y^2) l (pairApprox z x) (pairApprox x y) := by
  obtain ⟨ha,hA⟩ := pair_bounds hz hx
  obtain ⟨hb,hB⟩ := pair_bounds hx hy
  have ha' : 0 < pairApprox z x := by linarith
  have hb' : 0 < pairApprox x y := by linarith
  have h := phi_comparison hx ha' hb' hl (by linarith) (by linarith) (by linarith) hA hB hll
  unfold late pairRoot
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (phi_positive hx (ha'.trans_le hA) (hb'.trans_le hB) (hl.trans_le hll)).le h 2)
      (by positivity)

theorem stage_le_majorant (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    stageBound x y z ≤ majorant x y z := by
  obtain ⟨hl,hL⟩ := triple_bounds hx hy hz
  have hs := add_pos (add_pos hx hy) hz
  have hn := norm_le_sum hx hy hz
  unfold stageBound majorant stages tripleRoot
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add le_rfl (mid_comparison hx hy hz hs hl hL))
      (mid_comparison hy hz hx hs hl hL)) (mid_comparison hz hx hy hs hl hL))
      (by positivity))
    (add_le_add (add_le_add (late_comparison hx hy hz hs hl hL hn)
      (late_comparison hy hz hx hs hl hL (by linarith)))
      (late_comparison hz hx hy hs hl hL (by linarith)))

theorem stage_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    stageBound (1+u+v) (1+v) 1 ≤ gain - chi * penalty (1+u+v) (1+v) 1 :=
  (stage_le_majorant (x := 1+u+v) (y := 1+v) (z := 1) (by positivity) (by positivity) (by positivity)).trans
    (majorant_bound hu hv)

theorem stage_strict {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v) :
    stageBound (1+u+v) (1+v) 1 < gain - chi * penalty (1+u+v) (1+v) 1 :=
  lt_of_le_of_lt (stage_le_majorant (x := 1+u+v) (y := 1+v) (z := 1) (by positivity) (by positivity) (by positivity))
    (majorant_strict hu hv hp)

end ThreeIndicators
