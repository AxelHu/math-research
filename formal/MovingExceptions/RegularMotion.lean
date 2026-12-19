import MovingExceptions.MotionDet

/-! Surjectivity is needed at the reference point only. The same
closed rectangle supports the Taylor estimate, all continuation
bounds, and every projected coordinate. -/
noncomputable section
namespace MovingExceptions.Motion
open Function Filter Topology Strips Metric Set Module
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}
  {P : E × Y → X →L[ℝ] Target k}

theorem local_rank {t : E × Y} (ha : AnalyticAt ℝ P t) (hr : Surjective (P t)) :
    ∀ᶠ s in 𝓝 t, AnalyticAt ℝ P s ∧ Surjective (P s) := by
  have hc : ContinuousAt (fun s => (P s).comp (P s).adjoint) t :=
    ha.continuousAt.clm_comp (ContinuousLinearMap.adjoint.continuous.continuousAt.comp ha.continuousAt)
  have hu : ∀ᶠ s in 𝓝 t, IsUnit ((P s).comp (P s).adjoint) :=
    hc (Units.isOpen.mem_nhds (gram_unit hr))
  filter_upwards [ha.eventually_analyticAt,hu] with s hs hv
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hv).2 x
  exact ⟨(P s).adjoint y,hy⟩

theorem rectangle {a : E} {x : Y} (ha : AnalyticAt ℝ P (a,x)) (hr : Surjective (P (a,x))) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℝ P (closedBall a r ×ˢ closedBall x r) ∧
      ∀ t ∈ closedBall a r ×ˢ closedBall x r, Surjective (P t) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (local_rank ha hr)
  rw [← closedBall_prod_same] at h
  exact ⟨r,hr,fun t ht => (h ht).1,fun t ht => (h ht).2⟩

variable [FiniteDimensional ℝ X]

theorem test_bounds {s : Set (E × Y)} (hs : IsCompact s) (hv : Convex ℝ s)
    (ha : AnalyticOnNhd ℝ P s) (hr : ∀ t ∈ s, Surjective (P t)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ s, ∀ z, ‖tests P t z‖ ≤ B) ∧
      ∀ a x y, (a,x) ∈ s → (a,y) ∈ s → ∀ z,
      ∃ w, P (a,x) w = 0 ∧ ‖w‖ ≤ 1 ∧
        ‖tests P (a,y) z - (part P (a,x)).flip w‖ ≤ B*‖y-x‖ := by
  obtain ⟨B,hB,hb,hc⟩ := change hs hv ha hr
  let e := stdOrthonormalBasis ℝ X
  exact ⟨B,hB,fun t ht z => hb t ht (e z) (e.orthonormal.1 z).le,
    fun a x y hx hy z => hc a x y hx hy (e z) (e.orthonormal.1 z).le⟩

end MovingExceptions.Motion
