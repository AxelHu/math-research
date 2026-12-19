import MovingExceptions.ClosedSpan

/-! Differentiate a membership relation by a difference quotient in the
original finite-dimensional parameter space. Analytic fractions appear
only as algebraic coefficients. -/
namespace MovingExceptions

open Module Submodule Filter Topology

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

noncomputable def rowSpace (K : Type*) [Field K] [Module K E] (D : W →ₗ[ℝ] E)
    (a : ι → W) : Submodule K E :=
  span K (Set.range fun i => D (a i))

noncomputable def combine (D : W →ₗ[ℝ] E) (c : ι → K) : (ι → W) →ₗ[ℝ] E where
  toFun a := ∑ i, c i • D (a i)
  map_add' a b := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [FiniteDimensional ℝ W] [FiniteDimensional K E] in
theorem combine_mem (D : W →ₗ[ℝ] E) (c : ι → K) (a : ι → W) :
    combine D c a ∈ rowSpace K D a :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i)))

/-- If a moving vector belongs to the moving span and x is represented
by coefficients c at the base point, its derivative is the combination
of the row velocities with those coefficients, modulo the base span. -/
theorem differentiate_membership (D : W →ₗ[ℝ] E) (a b : ι → W) (c : ι → K)
    (x y : W) (da : ℝ → ι → W) (dx : ℝ → W)
    (hb : Tendsto da (𝓝[≠] 0) (𝓝 b)) (hy : Tendsto dx (𝓝[≠] 0) (𝓝 y))
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), finrank K (rowSpace K D (a + t • da t)) ≤
      finrank K (rowSpace K D a))
    (hx : D x = combine D c a)
    (hmove : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D (x + t • dx t) ∈ rowSpace K D (a + t • da t)) :
    D y - combine D c b ∈ rowSpace K D a := by
  let Z := (ι → W) × (ι → W) × W
  let T (i : ι) : Z →ₗ[ℝ] E :=
    D.comp ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _))
  let H : Z →ₗ[ℝ] E :=
    (D.comp (LinearMap.snd ℝ _ _) - (combine D c).comp (LinearMap.fst ℝ _ _)).comp
      (LinearMap.snd ℝ _ _)
  let z (t : ℝ) : Z := (a + t • da t,da t,dx t)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun t : ℝ => a + t • da t) (𝓝[≠] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (ht.smul hb)
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 (a,b,y)) := ha.prodMk_nhds (hb.prodMk_nhds hy)
  refine closed_span (K := K) T H (a,b,y) z hz hr ?_
  filter_upwards [hmove,self_mem_nhdsWithin] with t hm ht
  have ht0 : t ≠ 0 := ht
  let V := rowSpace K D (a + t • da t)
  have hv := V.sub_mem hm (combine_mem D c (a + t • da t))
  rw [map_add,map_smul,hx,map_add,map_smul,add_sub_add_left_eq_sub,← smul_sub] at hv
  have hv' := (V.restrictScalars ℝ).smul_mem t⁻¹ hv
  rw [inv_smul_smul₀ ht0] at hv'
  exact hv'

end MovingExceptions
