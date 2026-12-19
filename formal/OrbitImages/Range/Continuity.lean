import OrbitImages.Range.Path
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-! Even with infinitely many kernels the path is monotone and
Lipschitz. The two endpoint values can be interpolated simultaneously
with an ordered pair of parameters. -/

open Set OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
    {S : Sym r ι} (M : Model S) {s : ℝ} {p : Trial L} {u z : ℝ}

theorem score_increment (hp : M.valid s p) (huz : u ≤ z) (w : L) :
    M.score s p u w ≤ M.score s p z w ∧
    M.score s p z w ≤ M.score s p u w + r.dim ⊤ * (z-u) := by
  have hn := mul_nonneg (r.nonneg ⊤) (sub_nonneg.mpr huz)
  have a := quotient_le hp.2 w
  have b := quotient_nonneg hp.2 w
  have hlo : quotient r s p u w ≤ quotient r s p z w := by
    unfold quotient
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr huz)]
  have hhi : quotient r s p z w ≤ quotient r s p u w + r.dim ⊤ * (z-u) := by
    unfold quotient
    linarith [mul_nonneg (r.nonneg w) (sub_nonneg.mpr huz), mul_nonneg b (sub_nonneg.mpr huz)]
  constructor
  · exact add_le_add le_rfl (min_le_min_left s hlo)
  · unfold score
    rw [add_assoc, min_add]
    exact add_le_add le_rfl (min_le_min (le_add_of_nonneg_right hn) hhi)

theorem path_increment (hp : M.valid s p) (huz : u ≤ z) :
    M.path s p u ≤ M.path s p z ∧
    M.path s p z ≤ M.path s p u + r.dim ⊤ * (z-u) := by
  obtain ⟨w,hw,we⟩ := M.path_attain s p u
  obtain ⟨v,hv,ve⟩ := M.path_attain s p z
  constructor
  · exact (M.path_le s p u hv).trans ((M.score_increment hp huz v).1.trans_eq ve)
  · rw [← we]
    exact (M.path_le s p z hw).trans (M.score_increment hp huz w).2

theorem path_lipschitz (hp : M.valid s p) :
    LipschitzWith (r.val ⊤) (M.path s p) := by
  have step (u z : ℝ) (h : u ≤ z) :
      dist (M.path s p z) (M.path s p u) ≤ r.dim ⊤ * dist z u := by
    obtain ⟨h1,h2⟩ := M.path_increment hp h
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_natCast]
  rcases le_total y x with h|h
  · exact step y x h
  · rw [dist_comm,dist_comm x y]
    exact step x y h

theorem path_triangle (hp : M.valid s p) (he : M.cost s p = M.lower s) {x y : ℝ}
    (hx : M.lower s ≤ x) (hxy : x ≤ y) (hy : y ≤ M.upper s) :
    ∃ u z : ℝ, 0 ≤ u ∧ u ≤ z ∧ z ≤ 1 ∧ M.path s p u = x ∧ M.path s p z = y := by
  have hcont := (M.path_lipschitz hp).continuous
  have h0 := M.path_zero hp he
  have h1 := M.path_one s p ((r.nonneg _).trans hp.2.low) (hp.2.high.trans (r.mono le_top))
  have hx' : M.path s p 0 ≤ x := h0.trans_le hx
  have hy' : y ≤ M.path s p 1 := hy.trans_eq h1.symm
  obtain ⟨z,hz,hzy⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one)
    hcont.continuousOn (show y ∈ Icc _ _ from ⟨hx'.trans hxy,hy'⟩)
  obtain ⟨u,hu,hux⟩ := intermediate_value_Icc hz.1 hcont.continuousOn
    (show x ∈ Icc _ _ from ⟨hx',hxy.trans_eq hzy.symm⟩)
  exact ⟨u,z,hu.1,hu.2,hz.2,hux,hzy⟩

end OrbitRange.Model
