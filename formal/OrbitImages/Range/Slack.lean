import OrbitImages.Range.Approx

/-! Quantifier order for the two populations: first the ordered
parameters and minimizing kernels, then an arbitrarily small common
positive slack that works for both populations. -/

open OrbitFlags

namespace OrbitRange.Model

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
    {S : Sym r ι} (M : Model S) {s : ℝ} {p : Trial L} {u z : ℝ}

theorem slack {d s u z δ : ℝ} (hs : 0 < s) (hd : s < d)
    (hu : 0 < u) (huz : u ≤ z) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ s*(1+2*ε) < (1-u)*s + u*d ∧
      s*(1+2*ε) < (1-z)*s + z*d := by
  have hr := mul_pos hu (sub_pos.mpr hd)
  have ht : 0 < 2*s := by linarith
  obtain ⟨ε,hε,hε'⟩ := exists_between
    (lt_min hδ (div_pos hr ht))
  have he := (lt_div_iff₀ ht).1 (lt_min_iff.mp hε').2
  have hm := mul_le_mul_of_nonneg_right huz (sub_nonneg.mpr hd.le)
  exact ⟨ε,hε,(lt_min_iff.mp hε').1,by linarith,by linarith⟩

theorem parameters (hs : 0 < s) (hd : s < r.dim ⊤) {x y δ : ℝ}
    (hx : M.lower s ≤ x) (hxy : x ≤ y) (hy : y ≤ M.upper s) (hδ : 0 < δ) :
    ∃ (p : Trial L) (u z : ℝ) (a b : L),
      M.valid s p ∧ M.cost s p = M.lower s ∧ 0 < u ∧ u ≤ z ∧ z ≤ 1 ∧
      M.kernels a ∧ M.kernels b ∧
      M.score s p u a = M.path s p u ∧ M.score s p z b = M.path s p z ∧
      x ≤ M.path s p u ∧ M.path s p u < x+δ ∧
      y ≤ M.path s p z ∧ M.path s p z < y+δ ∧
      ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
        s*(1+2*ε) < (1-u)*s + u*r.dim ⊤ ∧ s*(1+2*ε) < (1-z)*s + z*r.dim ⊤ := by
  obtain ⟨p,hp,he⟩ := M.attain hs.le hd.le
  obtain ⟨u,z,hu,huz,hz,hx',hx'',hy',hy''⟩ := M.approximate_triangle hp he hx hxy hy hδ
  obtain ⟨a,ha,he₁⟩ := M.path_attain s p u
  obtain ⟨b,hb,he₂⟩ := M.path_attain s p z
  exact ⟨p,u,z,a,b,hp,he,hu,huz,hz,ha,hb,he₁,he₂,hx',hx'',hy',hy'',
    fun _ hη => slack hs hd hu huz hη⟩

end OrbitRange.Model
