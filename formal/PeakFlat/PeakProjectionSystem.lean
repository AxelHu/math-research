import PeakFlat.PeakProjectionMeasure
import PeakFlat.ScaledSimilarityClosure

/-! Restrict the actual IFS to invariant subspaces. Scaled orthogonal
actions commute with the star projection and the law is a true pushforward. -/
noncomputable section
namespace PeakFlat.PeakProjectionSystem
open MeasureTheory Filter Set Topology ActualFourierLaw ActualMeshRate PeakProjectionMeasure
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem scaled_isometry_projection_commutes (W : Submodule ℝ V) (U : V ≃ₗᵢ[ℝ] V)
    (hW : W.map U.toLinearMap=W) (r : ℝ) (x : V) :
    (r • U.toContinuousLinearEquiv.toContinuousLinearMap) (W.starProjection x) =
      W.starProjection ((r • U.toContinuousLinearEquiv.toContinuousLinearMap) x) := by
  have h : U (W.starProjection x)=W.starProjection (U x) := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · have H : U (W.starProjection x) ∈ W.map U.toLinearMap :=
        ⟨W.starProjection x,W.starProjection_apply_mem x,rfl⟩
      exact (congrArg (fun K : Submodule ℝ V => U (W.starProjection x) ∈ K) hW).mp H
    · intro y hy
      rw [←hW] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      change inner ℝ (U x-U (W.starProjection x)) (U z)=0
      rw [← map_sub,U.inner_map_map]
      exact W.starProjection_inner_eq_zero x z hz
  simp only [ContinuousLinearMap.smul_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,map_smul,h]

omit [MeasurableSpace V] [BorelSpace V] in
def restrictLinear (W : Submodule ℝ V) (A : V →L[ℝ] V) : W →L[ℝ] W :=
  (W.orthogonalProjection.comp A).comp W.subtypeL

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrictLinear_commutes (W : Submodule ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x,A (W.starProjection x)=W.starProjection (A x)) (x : V) :
    restrictLinear W A (W.orthogonalProjection x)=W.orthogonalProjection (A x) := by
  apply Subtype.ext
  change W.starProjection (A (W.starProjection x))=W.starProjection (A x)
  rw [hA x]
  exact Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrictLinear_coe (W : Submodule ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x,A (W.starProjection x)=W.starProjection (A x)) (u : W) :
    (restrictLinear W A u : V) = A u := by
  have h := hA u
  rw [Submodule.starProjection_eq_self_iff.mpr u.2] at h
  exact h.symm

theorem project_selfsimilar_law (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W]
    {J : ℕ} (ν : Measure V) (A : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ≥0∞) (hA : ∀ i x,A i (W.starProjection x)=W.starProjection (A i x))
    (hν : ν=∑ i,p i • ν.map (fun x=>A i x+b i)) :
    ν.map W.orthogonalProjection=∑ i,p i • (ν.map W.orthogonalProjection).map
      (fun x=>restrictLinear W (A i) x+W.orthogonalProjection (b i)) := by
  have hP : Measurable W.orthogonalProjection := W.orthogonalProjection.continuous.measurable
  let M := Measure.mapₗ W.orthogonalProjection
  have hMap := congrArg M hν
  have hN (i : Fin J) : M (ν.map (fun x=>A i x+b i)) =
      (ν.map W.orthogonalProjection).map (fun x=>restrictLinear W (A i) x+W.orthogonalProjection (b i)) := by
    have hL : Measurable (fun x : V=>A i x+b i) := by fun_prop
    have hR : Measurable (fun x : W=>restrictLinear W (A i) x+W.orthogonalProjection (b i)) := by fun_prop
    change Measure.mapₗ W.orthogonalProjection (ν.map (fun x=>A i x+b i))=_
    rw [Measure.mapₗ_apply_of_measurable hP,Measure.map_map hP hL,Measure.map_map hR hP]
    congr 1
    funext x
    simp only [Function.comp_apply,map_add,restrictLinear_commutes W _ (hA i)]
  calc
    _ = M ν := (Measure.mapₗ_apply_of_measurable hP ν).symm
    _ = M (∑ i,p i • ν.map (fun x=>A i x+b i)) := hMap
    _ = _ := by simp only [_root_.map_sum,map_smul,hN]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem exists_extremizing_fourier_sequence [Nontrivial V]
    (ν : Measure V) [IsProbabilityMeasure ν] :
    ∃ ξ : ℕ → V,Tendsto (fun n=>‖ξ n‖) atTop atTop ∧
      Tendsto (fun n=>‖fourier ν (ξ n)‖) atTop (𝓝 (peakHeight ν)) := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0<e n := by dsimp only [e]; positivity
  choose ξ hN hA using (fun n : ℕ=>near_peakHeight ν (n:ℝ) (e n) (he n))
  have hξ : Tendsto (fun n=>‖ξ n‖) atTop atTop :=
    tendsto_atTop_mono hN tendsto_natCast_atTop_atTop
  refine ⟨ξ,hξ,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have hE : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.mp hE).2 _ (sub_pos.mpr ha)] with n hn
    linarith only [hn,hA n]
  · intro b hb
    have H : ∀ᶠ x in infinity V, ‖fourier ν x‖<b := eventually_lt_of_limsup_lt hb
      ⟨1,eventually_map.mpr (Eventually.of_forall (fourier_norm_le_one ν))⟩
    have T : Tendsto ξ atTop (infinity V) := tendsto_comap_iff.mpr hξ
    exact T.eventually H

#print axioms project_selfsimilar_law
#print axioms exists_extremizing_fourier_sequence
end PeakFlat.PeakProjectionSystem
