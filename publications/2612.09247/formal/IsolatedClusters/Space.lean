import PowerCrust
import IsolatedClusters.Windows

/-!
# Two analytic maps in space

The last coordinate recovers an entire word. The first coordinate then
selects the low side of the gap amplified by the rational shear.
-/

noncomputable section

namespace IsolatedClusters.Space

open PowerCrust

theorem coordinate (x y : E) : |x.1 - y.1| ≤ eu x y :=
  (components x y).1.trans (eu_compare x y).1

theorem windows : Windows K eu Prod.fst := by
  intro L ε hL hε
  have hk : 0 < 1 / (32 * (L + 1)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε hk) pl
  obtain ⟨hen, hln⟩ := lt_min_iff.mp hn
  have hn1 := (lt_div_iff₀ (by positivity : 0 < 32 * (L + 1))).mp hln
  have hn2 : p ^ n < 1 / 16 := by nlinarith [pw n]
  obtain ⟨N, P, hnN, hP, hz0, hsize⟩ := align n
  let D := p ^ (3 * N)
  have hD : 0 < D := pw _
  have hsmall : D ≤ p ^ n := pm (by omega)
  have hx := mul_lt_mul_of_pos_right hn1 hD
  have h0 := mul_pos (pw n) hD
  have ht := mul_lt_mul_of_pos_right hn2 hD
  refine ⟨P, fun v => (P v).1 < D, P 0, D / 4, 4 * (p ^ n * D),
    by positivity, by linarith, by linarith, by linarith, hP.maps K_start, ?_, ?_, ?_⟩
  · intro y hy he
    have hd : dist y (P 0) ≤ D / 4 := by
      rw [dist_comm]
      exact (eu_compare _ _).1.trans he
    exact hP.unique y hy (((components y (P 0)).2.2.trans hd).trans_lt (by
      change D / 4 < D
      linarith))
  · intro v _ he
    change (P 0).1 ≤ p ^ n * D at hz0
    linarith [(abs_le.mp he).1]
  · intro v hv hl
    have hs : dist (P v) (P 0) ≤ p ^ n * D :=
      (hsize v hv).resolve_right hl.not_ge
    have h := (eu_compare (P 0) (P v)).2
    rw [dist_comm] at h
    linarith

theorem conclusions : (¬ Uniform K eu) ∧ lowerExponents K eu = {0} :=
  ⟨windows.fail_uniform coordinate, windows.lower_zero coordinate (by intro z; simp [eu])⟩

end IsolatedClusters.Space
