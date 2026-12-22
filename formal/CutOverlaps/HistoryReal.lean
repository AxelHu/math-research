import CutOverlaps.HistorySections
import CutOverlaps.EnclosedLift

/-! Transfer from the original real interval to a compact complex set.
The loss is a single fixed constant independent of n and of both words. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots


variable {A : Type*} {f : A → ℝ → ℝ} {φ : A → ℂ → ℂ} {I J E : Set ℝ}
    {U V Ω O : Set ℂ} [CompactSpace I] [CompactSpace U]

theorem interval_bridge (sys : RegularSystem f I J) (q : RegularSystem φ U V)
    (trace : Lift.Trace f φ I) (inter : (_root_.interior I).Nonempty)
    (eye : Lift.line I ⊆ closure Ω) (inside : closure Ω ⊆ U) (conn : IsPreconnected U) :
    ∃ K : ℕ, Bridge sys.inner q Ω K := by
  have forward (a : A) : MapsTo (f a) I I := fun _ hx => sys.forward a (sys.sub hx)
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace U)
  obtain ⟨b,price⟩ := Segment.to_dyadic (Metric.diam V)
  obtain ⟨K,hK,propagate⟩ := Segment.propagate compact conn q.inside inter
    (eye.trans inside) b
  refine ⟨K,hK,?_,?_⟩
  · intro n x y ε hε close
    rw [sys.close n x y hε]
    intro t ht
    have c := close _ (eye (show (t:ℂ) ∈ Lift.line I from ⟨t,ht,rfl⟩))
    rwa [trace.words forward _ _ ht, trace.words forward _ _ ht,
      Complex.isometry_ofReal.dist_eq] at c
  intro n x y j hj close
  rw [q.close _ _ _ (tolerance_pos _).le]
  have bound := Lift.contrast_bound q price n x y
  have small (t : ℝ) (ht : t ∈ I) :
      ‖composeMaps φ n x t - composeMaps φ n y t‖ ≤ Phase.period (K*j) := by
    rw [←dist_eq_norm,trace.words forward _ _ ht,trace.words forward _ _ ht,
      Complex.isometry_ofReal.dist_eq]
    exact (sys.close n x y (tolerance_pos _).le).mp close t ht
  intro z hz
  rw [dist_eq_norm]
  exact propagate j hj _ bound small z hz

theorem interval_sections [Fintype A] [Nonempty A]
    (sys : RegularSystem f I J) (q : RegularSystem φ U V)
    (trace : Lift.Trace f φ I) (inter : (_root_.interior I).Nonempty)
    (eye : Lift.line I ⊆ closure Ω) (dom : Neighborhood Ω O φ) (sub : O ⊆ U)
    (conn : IsPreconnected U) (supp : Suppression Ω O φ) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  obtain ⟨K,link⟩ := interval_bridge sys q trace inter eye (dom.contains.trans sub) conn
  have live := (Lift.line_live (inter.mono interior_subset)).mono eye
  exact sections sys.extension dom (closure_nonempty_iff.mp live) sub link supp

end CutOverlaps.History
