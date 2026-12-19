import OrbitImages.Range.Continuity

/-! Move both path parameters away from zero by a common amount,
retaining their order and leaving room for exact dimension normalization. -/

open OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  {S : Sym r ι} (M : Model S) {s : ℝ} {p : Trial L} {ε : ℝ}

theorem lift_parameter (hp : M.valid s p) {u z : ℝ} (hu : 0 ≤ u)
    (hz : 0 ≤ z) (he : r.dim ⊤ * z < ε) :
    M.path s p u ≤ M.path s p (max z u) ∧ M.path s p (max z u) < M.path s p u + ε := by
  obtain ⟨h,h'⟩ := M.path_increment hp (le_max_right z u)
  have hd : max z u - u ≤ max z 0 := by
    rw [sub_le_iff_le_add]
    exact max_le ((le_max_left z 0).trans (le_add_of_nonneg_right hu))
      (le_add_of_nonneg_left (le_max_right z 0))
  refine ⟨h,?_⟩
  rw [max_eq_left hz] at hd
  linarith [mul_le_mul_of_nonneg_left hd (r.nonneg ⊤)]

theorem approximate_triangle (hp : M.valid s p) (he : M.cost s p = M.lower s) {x y : ℝ}
    (hx : M.lower s ≤ x) (hxy : x ≤ y) (hy : y ≤ M.upper s) (hε : 0 < ε) :
    ∃ u z : ℝ, 0 < u ∧ u ≤ z ∧ z ≤ 1 ∧
      x ≤ M.path s p u ∧ M.path s p u < x + ε ∧
      y ≤ M.path s p z ∧ M.path s p z < y + ε := by
  obtain ⟨u,z,hu,huz,hz,hux,hzy⟩ := M.path_triangle hp he hx hxy hy
  let δ := min 1 (ε / (r.dim ⊤ + 1))
  have hd := add_pos_of_nonneg_of_pos (r.nonneg ⊤) zero_lt_one
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hd)
  have hδ' : r.dim ⊤ * δ < ε := by
    have h := (le_div_iff₀ hd).1 (min_le_right 1 (ε / (r.dim ⊤ + 1)))
    change δ * (r.dim ⊤ + 1) ≤ ε at h
    linarith
  have H := M.lift_parameter hp hu hδ.le hδ'
  have K := M.lift_parameter hp (hu.trans huz) hδ.le hδ'
  rw [hux] at H
  rw [hzy] at K
  exact ⟨max δ u, max δ z, hδ.trans_le (le_max_left _ _), max_le_max le_rfl huz,
    max_le (min_le_left _ _) hz, H.1,H.2,K⟩

end OrbitRange.Model
