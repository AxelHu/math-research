import HolomorphicOverlaps.PlaneLinearizer

/-!
# A common complex neighborhood and a single compact guard
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω Δ K : Set ℂ} {H F : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {f : List ι} {o μ : ℂ}

structure Neighborhood (Ω Δ : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  domain : IsOpen Ω
  compact : IsCompact (closure Ω)
  outer : IsOpen Δ
  connected : IsPreconnected Δ
  contains : closure Ω ⊆ Δ
  letters : ∀ i, Regular Δ (φ i)
  injective : ∀ i, InjOn (φ i) Δ
  inside : ∀ i, MapsTo (φ i) Δ Ω

namespace Neighborhood

lemma sub (h : Neighborhood Ω Δ φ) : Ω ⊆ Δ := subset_closure.trans h.contains

lemma maps (h : Neighborhood Ω Δ φ) (i : ι) : MapsTo (φ i) Ω Ω :=
  (h.inside i).mono_left h.sub

lemma returns (h : Neighborhood Ω Δ φ) (hn : f ≠ []) :
    MapsTo (word φ f) Δ Ω := by
  cases f with
  | nil => exact (hn rfl).elim
  | cons i w => exact (word_maps h.maps w).comp (h.inside i)

lemma guard (h : Neighborhood Ω Δ φ) (g : ConformalMap Δ H) :
    ∃ L, IsCompact L ∧ closure (H '' Ω) ⊆ interior L ∧ L ⊆ H '' Δ := by
  have hc := (g.image_bounded h.compact h.contains).isCompact_closure
  have hs := g.image_closure h.compact h.contains
  obtain ⟨r, hr, hk⟩ := hc.exists_cthickening_subset_open
    (g.image_open (Subset.refl _) h.outer) hs
  refine ⟨_, hc.cthickening, ?_, hk⟩
  exact (self_subset_thickening hr _).trans
    ((subset_interior_iff_isOpen.mpr isOpen_thickening).trans
      (interior_mono (thickening_subset_cthickening _ _)))

end Neighborhood

def Compares (κ : Type*) (Ω Δ : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ) : Prop :=
  ∃ L, IsCompact L ∧ closure (H '' Ω) ⊆ interior L ∧ L ⊆ H '' Δ ∧
    ∀ (z : ℂ) (r : ℝ) (A : Layout κ) (b : κ → κ),
      closedBall z r ⊆ H '' Ω → A.Room z r 0 →
      Involutive b → (∀ s, b s ≠ s) →
      DiskTheorem (H '' Δ) (fun i => rechart Δ H (φ i)) (H '' Ω) L A b z r

end HolomorphicOverlaps
