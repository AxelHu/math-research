import CutOverlaps.WordDistortion
import CutOverlaps.SampledSlope

/-! The point of any presentation belongs to every nonempty
compact forward-invariant subset of the core. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion
open Components Phase

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J} [CompactSpace I]

theorem in_core (s : Presentation r.inner K) (compact : IsCompact Z) (live : Z.Nonempty)
    (sub : Z ⊆ I) (forward : ∀ a, MapsTo (g a) Z Z) (y : Path A) :
    (s.point y:𝕜) ∈ Z := by
  obtain ⟨x,hx⟩ := live
  let u (n : ℕ) := composeMaps g n y x
  have h : Tendsto u atTop (𝓝 (s.point y:𝕜)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [r.shrinking.uniform pos] with n close
    have near := close y ⟨x,sub hx⟩ (s.point (shift n y))
    rw [s.word,Subtype.dist_eq,r.value] at near
    exact near
  exact compact.isClosed.mem_of_tendsto h
    (Eventually.of_forall fun n => compose_invariant forward n y hx)

end CutOverlaps.Distortion
