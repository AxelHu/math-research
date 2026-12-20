import AnalyticOverlaps.FieldWordGap

/-!
# A guard around the closed tube at every smaller radius
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {I : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {s d : ℝ} {i : ι}

def Protected (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) : Prop :=
  IsOpen D ∧ IsCompact L ∧ closure D ⊆ interior L ∧ L ⊆ Ω ∧
    ∀ (P : Polynomial ℝ) (c : ℝ) (J K : Set ℂ) (T : ℝ) (X : ℝ → ℂ → ℂ),
      IsCompact K → K ⊆ D → Paths (c • fun z => P.eval₂ (algebraMap ℝ ℂ) z) J K T X →
      ∀ ε : ℝ, 0 < ε → Executable Ω φ D L J T X ε

theorem IntervalModel.guarded (h : IntervalModel I φ i s H) (hb : Bornology.IsBounded I)
    (hd : 0 < d) (hd' : d < s) :
    ∃ t, d < t ∧ t < s ∧ ∃ L, Protected (H '' thickening t I)
      (fun j => rechart (thickening s I) H (φ j)) (H '' thickening d I) L := by
  obtain ⟨t, ht, ht'⟩ := exists_between hd'
  have hdt := thickening_mono ht.le I
  have hts := thickening_mono ht'.le I
  have hds := hdt.trans hts
  have hs := h.chart.restrict hts isOpen_thickening
  have hc : IsCompact (closure (thickening d I)) := hb.thickening.isCompact_closure
  have hcl := (closure_thickening_subset_cthickening d I).trans
    (cthickening_subset_thickening' (hd.trans ht) ht I)
  have hcb := (hs.image_bounded hc hcl).isCompact_closure
  have hsub := hs.image_closure hc hcl
  obtain ⟨r, hr, hr'⟩ := hcb.exists_cthickening_subset_open
    (h.chart.image_open hts isOpen_thickening) hsub
  have hin : closure (H '' thickening d I) ⊆
      interior (cthickening r (closure (H '' thickening d I))) :=
    (self_subset_thickening hr _).trans
      ((subset_interior_iff_isOpen.mpr isOpen_thickening).trans
        (interior_mono (thickening_subset_cthickening _ _)))
  have ho := h.chart.image_open hds isOpen_thickening
  refine ⟨t, ht, ht', _, ho, hcb.cthickening, hin, hr', ?_⟩
  exact h.all t (hd.trans ht) ht' _ _ ho (subset_closure.trans (hin.trans interior_subset))
    hcb.cthickening hr' (fun j => h.chart.maps_rechart hds (h.invariant d hd hd'.le j))

end AnalyticOverlaps.Field
