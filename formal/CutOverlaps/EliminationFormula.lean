import CutOverlaps.EliminationExact

/-! At full dimension no angular experiment is needed.
In the deficient case the algebraic height bound replaces
the geometric return-count argument. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Angles Geometric

attribute [local instance] outer_compact

variable {A D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] {g : A → ℂ → ℂ} {I : Set ℂ}
    (r : Realized g I D) (f : Angles.Readout ℂ D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (conn : IsPreconnected r.core) (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x)

include standard hp conn moves

theorem algebraic_dimension (letters : Elimination.Letters g r.core)
    (inputs : r.observation.ratio p < Fintype.card D →
    FiniteAngles p r.observation f) : r.Formula p (Fintype.card D) := by
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  obtain ⟨d⟩ := r.system.distortion compact
  have live : r.core.Nonempty := ⟨_,(r.observation.point (Classical.arbitrary _)).property⟩
  have h := r.observation.projection_bounds p
  have pos := r.observation.lyapunov_positive d live (Subset.refl _) p
  have cap := r.observation.ratio_cap d live (Subset.refl _) p
  have le : r.observation.ratio p ≤ rateOf r.system.inner p / r.observation.lyapunov p :=
    div_le_div_of_nonneg_right h.2 pos.le
  have eq : r.observation.ratio p =
      min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p) := by
    refine le_antisymm (le_min cap le) ?_
    rcases cap.eq_or_lt with full | thin
    · exact (min_le_left _ _).trans_eq full.symm
    have same := letters.equality hp conn (r.moving_iff.mpr moves) standard thin (inputs thin)
    rw [same]
    exact min_le_right _ _
  refine ⟨pos,h.1,h.2,r.rate p,eq,?_⟩
  rw [←eq]
  exact ⟨r.observation.entropy_profile d live (Subset.refl _) p,
    r.observation.grid_limit d live (Subset.refl _) p,
    r.observation.information_limit d live (Subset.refl _) p,
    r.observation.almost_grid d live (Subset.refl _) p,
    r.observation.image_hausdorff d live (Subset.refl _) p⟩

end CutOverlaps.Components.Realized
