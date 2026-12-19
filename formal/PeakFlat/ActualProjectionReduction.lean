import PeakFlat.PeakProjectionClock
import PeakFlat.ScaledSimilarityClosure

/-! The original IFS and an asymptotic transverse estimate give a literal
equal-peak reduction of its probability law on a nonzero subspace. -/
noncomputable section
namespace PeakFlat.ActualProjectionReduction
open MeasureTheory Filter Topology Finset ActualFourierLaw ActualMeshRate PeakProjectionMeasure PeakProjectionSystem
open PeakFlat.LowPassSchwartz PeakFlat.ScaledSimilarityClosure
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem adjoint_commutes_starProjection (W : Submodule ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x,A (W.starProjection x)=W.starProjection (A x)) (x : V) :
    A.adjoint (W.starProjection x)=W.starProjection (A.adjoint x) := by
  have h : W.starProjection.comp A = A.comp W.starProjection := by
    ext y
    exact (hA y).symm
  have H := congrArg (fun L : V →L[ℝ] V => L.adjoint) h
  have HP : W.starProjection.adjoint=W.starProjection := isSelfAdjoint_starProjection W
  dsimp only at H
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,HP] at H
  exact DFunLike.congr_fun H x

theorem actual_ifs_orthogonal_reduction [Nontrivial V]
    (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W]
    {J : ℕ} (ν : Measure V) [IsProbabilityMeasure ν] (A : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (hA : ∀ i x,A i (W.starProjection x)=W.starProjection (A i x))
    (r : Fin J → ℝ) {a β : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hr : ∀ i,a≤r i ∧ r i≤β) (hR : ∀ i,adjointRatio (A i) (r i))
    (hOrient : ∀ ξ : ℕ → V, Tendsto (fun n=>‖ξ n‖) atTop atTop →
      Tendsto (fun n=>‖fourier ν (ξ n)‖) atTop (𝓝 (peakHeight ν)) →
      Tendsto (fun n=>‖ξ n-W.starProjection (ξ n)‖/‖ξ n‖) atTop (𝓝 0)) :
    Nontrivial W ∧ peakHeight (ν.map W.orthogonalProjection)=peakHeight ν ∧
    ν.map W.orthogonalProjection =
      ∑ i,ENNReal.ofReal (p i) • (ν.map W.orthogonalProjection).map
        (fun x=>restrictLinear W (A i) x+W.orthogonalProjection (b i)) := by
  obtain ⟨ξ,hξ,hHeight⟩ := exists_extremizing_fourier_sequence ν
  obtain ⟨hW,hPeak⟩ := peakHeight_orthogonal_reduction W ν univ p (fun i _=>hp i) hm
    (fun i=>(A i).adjoint) (fun i x=>phase x (b i)) (fun i _ x=>phase_norm x (b i))
    (fourier_similarity_equation univ p A b ν (fun i _=>hp i) hν)
    r ha hβ hβ₁ (fun i _=>hr i) (fun i _=>hR i)
    (fun i _=>adjoint_commutes_starProjection W (A i) (hA i))
    ξ hξ hHeight (hOrient ξ hξ hHeight)
  exact ⟨hW,hPeak,project_selfsimilar_law W ν A b _ hA hν⟩

#print axioms actual_ifs_orthogonal_reduction
end PeakFlat.ActualProjectionReduction
