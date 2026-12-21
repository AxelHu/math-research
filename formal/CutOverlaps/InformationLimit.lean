import CutOverlaps.GridEvent
import CutOverlaps.Deviation

/-! Convergence in mean of the actual normalized grid
information, under the original assumptions on the process. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem information_limit :
    Tendsto (fun L : ℕ => ∫ x, |bits (p.law.real ((s.coding.cell 0 L).atPoint x)) / L -
      s.ratio p| ∂p.law) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro t lt
    exact Eventually.of_forall fun L => lt.trans_le (integral_nonneg fun _ => abs_nonneg _)
  intro ε pos
  have δ : 0 < ε/8 := by positivity
  have near := (s.grid_limit d live sub p).eventually
    (gt_mem_nhds (lt_add_of_pos_right (s.ratio p) δ))
  filter_upwards [near,s.event_estimate d live sub p δ,eventually_gt_atTop 0]
    with L mean localised large
  have mf : Measurable (s.surprise p L) := measurable_score _ _ _ _
  have it : Integrable (s.surprise p L) p.law := score_integrable _ _ _ _
  have bound := normalized_deviation (by positivity : (0:ℝ) < L) mf it localised
  have eq : (∫ x, s.surprise p L x ∂p.law) = entropyOf p (s.coding.cell 0 L) := by
    rw [entropyOf,entropy,setIntegral_univ]
    rfl
  rw [eq] at bound
  simp only [surprise,one_score] at bound
  refine bound.trans_lt ?_
  change entropyOf p (s.coding.cell 0 L) / L < s.ratio p + ε/8 at mean
  linarith only [mean,pos]

end CutOverlaps.Phase.Presentation
