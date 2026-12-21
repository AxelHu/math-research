import CutOverlaps.DifferenceReports

/-! Dimension with just the angular and conditional
first-return inputs. Even before using a return count, a
strict rate gap forces crowding at every fixed exponent. -/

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

theorem after_angles (thin : r.observation.ratio p < Fintype.card D)
    (sampling : FiniteAngles p r.observation f) :
    ExpReports r.system.inner p (r.observation.projectionEntropy p) ∧
    (r.Closing → rateOf r.system.inner p = r.observation.projectionEntropy p) := by
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have live : r.core.Nonempty := ⟨_,(r.observation.point (Classical.arbitrary _)).property⟩
  have inv (a : A) : MapsTo (g a) r.core r.core :=
    fun _ h => r.system.forward a (r.system.sub h)
  have smooth (a : A) : AnalyticOnNhd ℂ (g a) r.core := by
    have diff : DifferentiableOn ℂ (g a) (interior r.outer) := by
      intro x hx
      obtain ⟨_,_,d⟩ := r.system.regular a x (interior_subset hx)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact (diff.analyticOnNhd isOpen_interior).mono r.system.inside
  have moving : ¬ ∃ x ∈ r.core, ∀ a, g a x = x := by
    rintro ⟨x,hx,fixed⟩
    exact r.moving_iff.mpr moves ⟨⟨x,hx⟩,fun a => Subtype.ext (fixed a)⟩
  obtain ⟨θ,_,use⟩ := rate_from_products ℕ p hp r.system.inner r.system.extension r.observation
  have tests := r.holomorphic_tests f standard p hp compact live (Subset.refl _) conn inv
    smooth (r.system.strict_derivative compact) moving thin sampling θ
  have ordinary := Interpolate.ordinary hp (r.moving_iff.mpr moves) standard thin sampling
  obtain ⟨exp,control⟩ := (use _ ordinary).2 tests
  exact ⟨exp,fun close => le_antisymm (r.closing_bound exp close control)
    (r.observation.projection_bounds p).2⟩

theorem angular_dimension (inputs : r.observation.ratio p < Fintype.card D →
    FiniteAngles p r.observation f ∧ r.Closing) : r.Formula p (Fintype.card D) := by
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
    obtain ⟨angles,close⟩ := inputs thin
    have same := (r.after_angles f standard p hp conn moves thin angles).2 close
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
