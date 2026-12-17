import ProductFibres.Calendar

/-! Exact rank of the transverse parameter tested by a nonzero frequency.
The projection chart is (L,H) ↦ L + A ∘ H. -/
namespace ConditionalPowers
open Module Submodule ResonantClocks

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

theorem chart_kernel (H : E →ₗ[K] G) (L : E →ₗ[K] F) (A : G →ₗ[K] F) :
    (H.prod (L + A.comp H)).ker = (H.prod L).ker := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.prod_apply, Pi.prod, Prod.mk_eq_zero,
    LinearMap.add_apply, LinearMap.comp_apply]
  exact ⟨fun h => ⟨h.1, by simpa [h.1] using h.2⟩, fun h => ⟨h.1, by simp [h.1,h.2]⟩⟩

theorem chart_rank [FiniteDimensional K E] (V : Submodule K E)
    (H : E →ₗ[K] G) (L : E →ₗ[K] F) (A : G →ₗ[K] F) :
    finrank K ((V ⊓ (L + A.comp H).ker : Submodule K E).map H) +
      finrank K (V.map (L + A.comp H)) = finrank K (V.map (H.prod L)) := by
  rw [← ProductFibres.joint_rank V H (L + A.comp H)]
  have h := restricted_rank_nullity (H.prod (L + A.comp H)) V
  rw [chart_kernel] at h
  have h' := restricted_rank_nullity (H.prod L) V
  omega

/-- The map H ↦ θ H on the parameter matrices is onto for every
nonzero dual vector θ. -/
theorem all_rows (θ : F →ₗ[K] K) (hθ : θ ≠ 0) :
    Function.Surjective (fun A : G →ₗ[K] F => θ.comp A) := by
  obtain ⟨v,hv⟩ : ∃ v, θ v ≠ 0 := by
    by_contra! hh
    exact hθ (LinearMap.ext hh)
  intro p
  refine ⟨p.smulRight ((θ v)⁻¹ • v), ?_⟩
  ext g
  simp [hv]

/-- Independent variation of parameter blocks prevents cancellation
of all transverse derivatives at once. -/
theorem moving_test {ι : Type*} [Fintype ι] (a : ι → K) (h : ∃ i, a i ≠ 0)
    (V : Submodule K E) (P : ι → ι → E →ₗ[K] K)
    (hoff : ∀ i j, i ≠ j → P i j = 0)
    (hon : ∀ i, ∃ x ∈ V, P i i x ≠ 0) :
    ∃ j, ∃ x ∈ V, ∑ i, a i * P i j x ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := h
  obtain ⟨x,hx,hpx⟩ := hon j
  refine ⟨j,x,hx,?_⟩
  rw [Finset.sum_eq_single j (fun i _ hne => by simp [hoff i j hne]) (by simp)]
  exact mul_ne_zero hj hpx

end ConditionalPowers
