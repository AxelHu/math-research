import PeakFlat.Bridge.PeakDirections
import PeakFlat.ActualProjectionReduction

/-! The span of the positive orbit of a single limiting peak direction is
a reducing subspace, including when the original rotations are not finite. -/

noncomputable section
namespace PeakBridge.PeakSystem
open PeakFlat.PeakProjectionSystem PeakFlat.ActualProjectionReduction
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (T : PeakSystem I V)

def orbit (u : V) : Set V := {x | ∃ f ∈ T.positive, f u=x}

def orbitSpan (u : V) : Submodule ℝ V := Submodule.span ℝ (T.orbit u)

theorem center_mem (u : V) : u ∈ T.orbitSpan u :=
  Submodule.subset_span (show u ∈ T.orbit u from ⟨1,T.positive.one_mem,rfl⟩)

theorem orbit_stable (u : V) (i : I) {x : V} (hx : x ∈ T.orbitSpan u) :
    T.L i x ∈ T.orbitSpan u := by
  have h : (T.orbitSpan u).map (T.L i).toLinearMap ≤ T.orbitSpan u := by
    unfold orbitSpan
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨x,⟨f,hf,rfl⟩,rfl⟩
    have hi : T.L i ∈ T.positive := Submonoid.subset_closure ⟨i,rfl⟩
    exact ⟨T.L i*f,T.positive.mul_mem hi hf,rfl⟩
  exact h ⟨x,hx,rfl⟩

variable [FiniteDimensional ℝ V]

theorem frequency_commutes (u : V) (i : I) (x : V) :
    T.L i ((T.orbitSpan u).starProjection x) = (T.orbitSpan u).starProjection (T.L i x) := by
  let W := T.orbitSpan u
  have hr := T.a_pos.trans_le (T.lower i)
  let F : V →ₗᵢ[ℝ] V := {
    toLinearMap := ((T.r i)⁻¹ • T.L i).toLinearMap
    norm_map' := by
      intro z
      change ‖(T.r i)⁻¹ • T.L i z‖ = ‖z‖
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,T.ratio,inv_mul_cancel_left₀ hr.ne']
  }
  let U := LinearIsometryEquiv.ofSurjective F
    (LinearMap.injective_iff_surjective (f:=F.toLinearMap) |>.mp F.injective)
  have he : W.map U.toLinearMap=W := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨z,hz,rfl⟩
      exact W.smul_mem _ (T.orbit_stable u i hz)
    · exact (U.toLinearEquiv.finrank_map_eq W).ge
  have hu : T.r i • U.toContinuousLinearEquiv.toContinuousLinearMap=T.L i := by
    ext z
    change T.r i • (T.r i)⁻¹ • T.L i z = _
    rw [smul_inv_smul₀ hr.ne']
  have hh := scaled_isometry_projection_commutes W U he (T.r i) x
  rw [hu] at hh
  exact hh

theorem primal_commutes (u : V) (A : I → V →L[ℝ] V)
    (hA : ∀ i, (A i).adjoint = T.L i) (i : I) (x : V) :
    A i ((T.orbitSpan u).starProjection x) = (T.orbitSpan u).starProjection (A i x) := by
  have h := adjoint_commutes_starProjection (T.orbitSpan u) (T.L i) (T.frequency_commutes u i) x
  rw [← hA i,ContinuousLinearMap.adjoint_adjoint] at h
  exact h

end PeakBridge.PeakSystem
