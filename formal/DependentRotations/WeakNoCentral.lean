import DependentRotations.WeakDetSlope

/-!
# No nonzero central tangent on the closed derived subgroup

A nonzero skew tangent would have a nonzero scalar complex block of
positive dimension. The determinant on that block is one on the closed
derived subgroup, but moves to first order along the tangent.
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem no_central_tangent (hc : ∀ y, Continuous fun g : K => ρ g y)
    (X : E →L[ℝ] E) (hx : X ∈ tangentPlane ρ (closedDerived K))
    (hz : Subgroup.connectedComponentOfOne K ≤ operatorCentralizer ρ X) : X = 0 := by
  by_contra hn
  obtain ⟨m,hm,z,hz',F,h₁,hF,hM⟩ := (tangentPlane_skew hx).detecting_block hn
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hχ : ∀ g ∈ closedDerived K, (F (rotationOp ρ g)).det = 1 := by
    apply trivial_on_closedDerived (fun g => (F (rotationOp ρ g)).det)
      ((continuous_linear_det F).comp ht)
    · rw [rotationOp_one,h₁,Matrix.det_one]
    · intro x y hy
      rw [rotationOp_mul,hM _ _ (hz hy),Matrix.det_mul]
  have hd (g : closedDerived K) :
      (1 + F (displacement ρ g.val)).det = (1 + F 0).det := by
    rw [displacement,map_sub,h₁,map_zero,add_zero,Matrix.det_one,add_comm,sub_add_cancel]
    exact hχ g.val g.property
  have he := derivative_zero_span (g := fun g : closedDerived K => displacement ρ g.val)
    (differentiable_shift_det F 0).hasFDerivAt hd hx
  have hne : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  exact (mul_ne_zero hne hz') ((det_slope F hF).symm.trans he)

theorem closedDerived_plane_eq (hc : ∀ y, Continuous fun g : K => ρ g y) :
    bracketPlane ρ (closedDerived K) = tangentPlane ρ (closedDerived K) := by
  haveI : (closedDerived K).Normal := closedDerived_normal
  exact plane_eq_of_no_central ρ (closedDerived K) hc (no_central_tangent ρ hc)

theorem closedDerived_spanned (hc : ∀ y, Continuous fun g : K => ρ g y) :
    tangentUnits ρ (closedDerived K) ⊆ bracketPlane ρ (closedDerived K) := by
  rw [closedDerived_plane_eq ρ hc]
  exact Submodule.subset_span

end DependentRotations.Mixing
