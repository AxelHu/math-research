import MovingExceptions.RegularMotion

/-! Compact normalization operators and a tube in the original
parameter and source variables, uniform over all those operators. -/
noncomputable section
namespace MovingExceptions.Motion
open Set Function Metric Strips

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PseudoMetricSpace E] {k : ℕ}
    {C : Set (X →L[ℝ] X)}

theorem frame_bounds [CompleteSpace X] (hc : IsCompact C) (hi : ∀ T ∈ C, Bijective T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : X ≃L[ℝ] X, F.toContinuousLinearMap ∈ C →
      ‖F.symm.toContinuousLinearMap‖ ≤ K ∧ ‖F.toContinuousLinearMap‖ ≤ K := by
  have hu (T) (ht : T ∈ C) : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr (hi T ht)
  have hi' : ContinuousOn Ring.inverse C :=
    fun T ht => (analyticOnNhd_inverse (𝕜:=ℝ) _ (hu T ht)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hi'
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨max 0 (max A B),le_max_left ..,fun F hf => ?_⟩
  have he : Ring.inverse F.toContinuousLinearMap = F.symm.toContinuousLinearMap := by
    ext x
    apply F.injective
    change F _ = F (F.symm x)
    rw [F.apply_symm_apply]
    exact congrArg (fun T : X →L[ℝ] X => T x) (Ring.mul_inverse_cancel _ (hu _ hf))
  rw [← he]
  exact ⟨(hA _ hf).trans ((le_max_left ..).trans (le_max_right ..)),
    (hB _ hf).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem common_radius (hc : IsCompact C) {P : E → X →L[ℝ] Target k} {t : E}
    (ha : ContinuousAt P t) {O : Set (X →L[ℝ] Target k)} (ho : IsOpen O)
    (hO : ∀ F ∈ C, (P t).comp F ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ closedBall t r, ∀ F ∈ C, (P s).comp F ∈ O := by
  let f : (X →L[ℝ] Target k) × (X →L[ℝ] X) → (X →L[ℝ] Target k) := fun z => z.1.comp z.2
  have h : ({P t} : Set _) ×ˢ C ⊆ f ⁻¹' O := by
    rintro ⟨Q,F⟩ ⟨rfl,hF⟩
    exact hO F hF
  obtain ⟨U,V,hU,_,hu,hv,h'⟩ :=
    generalized_tube_lemma isCompact_singleton hc
      (ho.preimage (show Continuous f from continuous_fst.clm_comp continuous_snd)) h
  obtain ⟨r,hr,ha'⟩ := nhds_basis_closedBall.mem_iff.mp
    (ha (hU.mem_nhds (hu (mem_singleton (P t)))))
  exact ⟨r,hr,fun s hs F hf => h' (show (P s,F) ∈ U ×ˢ V from ⟨ha' hs,hv hf⟩)⟩

end MovingExceptions.Motion
