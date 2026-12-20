import AnalyticOverlaps.FieldObservedChart

/-!
# The dichotomy in the constructed coordinate
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function
open scoped ComplexConjugate

variable {ι : Type*} [Finite ι] {Ω D I : Set ℂ} {H : ℂ → ℂ} {φ : ι → ℂ → ℂ}
variable {p q : ℕ → List ι} {C : ℝ} {e : ℕ → ℝ} {a b ρ : ℝ} {i : ι}

def InCoordinate (φ : ι → ℂ → ℂ) (Ω D : Set ℂ) (H : ℂ → ℂ) : Prop :=
  (∀ j, ProjectiveOn (H '' D) (rechart Ω H (φ j))) ∨
    PolynomialExecutions (H '' D) (fun j => rechart Ω H (φ j))

theorem FastOn.in_coordinate (h : FastOn φ p q I C e) (hH : Coordinate Ω H)
    (hsub : closure D ⊆ Ω) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDb : Bornology.IsBounded D) (hI : I ⊆ D) (hIc : IsCompact I)
    (hIconn : IsPreconnected I) (hIr : ∀ z ∈ I, z.im = 0) (hb : (b : ℂ) ∈ I)
    (hne : ∃ z ∈ I, z ≠ (b : ℂ)) (hz : H b = 0)
    (hφ : ∀ j, Branch Ω (φ j)) (hi : ∀ j, InjOn (φ j) Ω)
    (hmap : ∀ j, MapsTo (φ j) D D) (hreal : ∀ j, MapsTo (φ j) I I)
    (hlin : ∀ z ∈ Ω, H (φ i z) = (a : ℂ) * H z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j b = b) :
    InCoordinate φ Ω D H := by
  have hd : D ⊆ Ω := subset_closure.trans hsub
  have hf (j : ι) := hH.branch_rechart (hφ j)
  obtain ⟨_, hr⟩ := h.rechart hH (hI.trans hd) hIc (fun j => (hφ j).maps) hreal
  have hclos := hH.image_closure hDb.isCompact_closure hsub
  have hzero : (0 : ℂ) ∈ H '' I := ⟨b, hb, hz⟩
  have hother : ∃ z ∈ H '' I, z ≠ (0 : ℂ) := by
    obtain ⟨z, hzi, hn⟩ := hne
    exact ⟨H z, mem_image_of_mem _ hzi, fun he =>
      hn (hH.injective (hd (hI hzi)) (hd (hI hb)) (he.trans hz.symm))⟩
  refine hr.embeddings (i := i) (hH.image_convex (hI.trans hd) hIconn hIr)
    hzero hother (image_mono hI) (hH.image_open hd hD)
    (hDc.image H (hH.image_continuous hd)) (hH.image_bounded hDb.isCompact_closure hsub)
    (fun j => (hf j).analytic.mono hclos)
    (fun j => (hH.inj_rechart (hi j) (hφ j).maps).mono hclos)
    (fun j z hzi => (hf j).noncritical z (hclos hzi))
    (fun j _ hxi => (hf j).real _ (image_mono hd hxi))
    (fun j => hH.maps_rechart hd (hmap j)) ?_ ha ha' ?_
  · rintro _ ⟨z, hzi, rfl⟩
    rw [hH.rechart_at _ (hd hzi), hlin _ (hd hzi)]
  intro hfix
  apply hm
  intro j
  have hj := hfix j
  rw [← hz, hH.rechart_at _ (hd (hI hb))] at hj
  exact hH.injective ((hφ j).maps (hd (hI hb))) (hd (hI hb)) hj

theorem FastOn.attractor (h : FastOn φ p q I C e)
    (ha0 : Attractor Ω (φ i) b a ρ) (hc : IsPreconnected Ω) (hs : MapsTo conj Ω Ω)
    (hsub : closure D ⊆ Ω) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDb : Bornology.IsBounded D) (hI : I ⊆ D) (hIc : IsCompact I)
    (hIconn : IsPreconnected I) (hIr : ∀ z ∈ I, z.im = 0) (hb : (b : ℂ) ∈ I)
    (hne : ∃ z ∈ I, z ≠ (b : ℂ))
    (hφ : ∀ j, Branch Ω (φ j)) (hi : ∀ j, InjOn (φ j) Ω)
    (hmap : ∀ j, MapsTo (φ j) D D) (hreal : ∀ j, MapsTo (φ j) I I)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j b = b) :
    InCoordinate φ Ω D (koenigs (φ i) b a) :=
  h.in_coordinate (ha0.coordinate hc hs (hφ i).real (hi i) (hφ i).noncritical)
    hsub hD hDc hDb hI hIc hIconn hIr hb hne ha0.coordinate_center
    hφ hi hmap hreal (fun _ hz => ha0.linearizes hz) ha ha' hm

end AnalyticOverlaps.Field
