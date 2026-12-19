import MovingExceptions.Secants
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! First variations from differentiable families of rows. A lift is
required only for each scalar member individually. -/
namespace MovingExceptions

open Module Submodule Filter Topology

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

def AdmissibleVelocity (K : Type*) [Field K] [Module K E]
    (D : W →ₗ[ℝ] E) (a b : ι → W) : Prop :=
  ∃ γ : ℝ → ι → W, γ 0 = a ∧ HasDerivAt γ b 0 ∧
    (∀ᶠ t in 𝓝 0, finrank K (rowSpace K D (γ t)) ≤ finrank K (rowSpace K D a)) ∧
    ∀ x : W, D x ∈ rowSpace K D a →
      ∃ u : ℝ → W, u 0 = x ∧ DifferentiableAt ℝ u 0 ∧
        ∀ᶠ t in 𝓝 0, D (u t) ∈ rowSpace K D (γ t)

omit [FiniteDimensional ℝ W] in
theorem recover_slope (u : ℝ → W) {x : W} (h : u 0 = x) (t : ℝ) (ht : t ≠ 0) :
    x + t • slope u 0 t = u t := by
  rw [slope_def_module,sub_zero,smul_inv_smul₀ ht,h,add_sub_cancel]

theorem membership_along_curve (D : W →ₗ[ℝ] E) (a b : ι → W) (c : ι → K)
    (γ : ℝ → ι → W) (hγ : γ 0 = a) (hb : HasDerivAt γ b 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank K (rowSpace K D (γ t)) ≤ finrank K (rowSpace K D a))
    (u : ℝ → W) (y : W) (hy : HasDerivAt u y 0)
    (hmove : ∀ᶠ t in 𝓝 0, D (u t) ∈ rowSpace K D (γ t))
    (hx : D (u 0) = combine D c a) :
    D y - combine D c b ∈ rowSpace K D a := by
  refine differentiate_membership D a b c (u 0) y _ _ hb.tendsto_slope hy.tendsto_slope ?_ hx ?_
  · filter_upwards [hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
    rwa [recover_slope γ hγ t ht]
  · filter_upwards [hmove.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
    rwa [recover_slope γ hγ t ht,recover_slope u rfl t ht]

theorem AdmissibleVelocity.relations {D : W →ₗ[ℝ] E} {a b : ι → W}
    (h : AdmissibleVelocity K D a b) (c : ι → K) (hc : combine D c a = 0) :
    combine D c b ∈ rowSpace K D a := by
  obtain ⟨γ,hγ,hb,hr,_⟩ := h
  have h := membership_along_curve D a b c γ hγ hb hr (fun _ => 0) 0
    (hasDerivAt_const _ _) (Eventually.of_forall fun t => by simp) (by simp [hc])
  simpa using h

theorem AdmissibleVelocity.lift {D : W →ₗ[ℝ] E} {a b : ι → W}
    (h : AdmissibleVelocity K D a b) (c : ι → K) (x : W) (hc : D x = combine D c a) :
    ∃ y : W, D y - combine D c b ∈ rowSpace K D a := by
  obtain ⟨γ,hγ,hb,hr,he⟩ := h
  obtain ⟨u,hu,hdu,hm⟩ := he x (hc.symm ▸ combine_mem D c a)
  exact ⟨_,membership_along_curve D a b c γ hγ hb hr u _ hdu.hasDerivAt hm (hu.symm ▸ hc)⟩

end MovingExceptions
