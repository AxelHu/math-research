import RealMultipliers.Words

/-! Compactness makes the selected slice a finite disjoint union of open intervals. -/
noncomputable section
open Filter Set Topology Function

namespace RealMultipliers
variable {U : Set ℂ} {S : Set (ℂ → ℂ)} {a : ℝ} {d : ℂ}

def FiniteIntervals (E : Set ℝ) : Prop :=
  ∃ I : Set (Set ℝ), I.Finite ∧ I.Pairwise Disjoint ∧
    (∀ J ∈ I, ∃ l r : ℝ, l < r ∧ J = Ioo l r) ∧ E = ⋃₀ I

theorem interval_form {J : Set ℝ} (hc : IsConnected J) (ho : IsOpen J)
    (hb : Bornology.IsBounded J) : ∃ l r : ℝ, l < r ∧ J = Ioo l r := by
  have hsub : J ⊆ Ioo (sInf J) (sSup J) := by
    intro t ht
    obtain ⟨l, r, ⟨hl, hr⟩, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
    obtain ⟨u, hlu, hut⟩ := exists_between hl
    obtain ⟨v, htv, hvr⟩ := exists_between hr
    exact ⟨(csInf_le hb.bddBelow (hJ ⟨hlu, hut.trans hr⟩)).trans_lt hut,
      htv.trans_le (le_csSup hb.bddAbove (hJ ⟨hl.trans htv, hvr⟩))⟩
  obtain ⟨t, ht⟩ := hc.nonempty
  exact ⟨sInf J, sSup J, (hsub ht).1.trans (hsub ht).2,
    Subset.antisymm hsub (hc.Ioo_csInf_csSup_subset hb.bddBelow hb.bddAbove)⟩

theorem bounded_slice (hb : Bornology.IsBounded U) (hd : d ≠ 0) :
    Bornology.IsBounded (slice U d) := by
  apply (hb.isCompact_closure.image (continuous_coord d)).isBounded.subset
  exact fun t ht => ⟨point d t, subset_closure ht, coord_point hd t⟩

theorem Normalized.finite_intervals (H : Normalized U S a) (hb : Bornology.IsBounded U)
    (hd : d ≠ 0) (line : ∀ z ∈ orbit S, (d * z).im = 0)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ U) (ho : orbit S ⊆ K) :
    FiniteIntervals (selected U S d) := by
  let P := point d '' selected U S d
  let J := K ∩ (U \ P)ᶜ
  let C := fun z => connectedComponentIn (slice U d) (coord d z)
  have hJ : IsCompact J := hK.inter_right (open_complement H.op hd).isClosed_compl
  have hcover : coord d '' J ⊆ ⋃ z ∈ orbit S, C z := by
    rintro _ ⟨w, ⟨hw, hn⟩, rfl⟩
    have hwP : w ∈ P := Classical.byContradiction fun h => hn ⟨hsub hw, h⟩
    obtain ⟨t, ⟨z, hz, ht⟩, rfl⟩ := hwP
    rw [coord_point hd]
    exact mem_biUnion hz ht
  obtain ⟨Z, hZ, hzfinite, hcov⟩ :=
    (hJ.image (continuous_coord d)).elim_finite_subcover_image
      (c := C) (fun _ _ => (open_slice H.op d).connectedComponentIn) hcover
  refine ⟨C '' Z, hzfinite.image C, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro t hx hy
    exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  · rintro _ ⟨z, hz, rfl⟩
    exact interval_form (isConnected_connectedComponentIn_iff.mpr
      (selected_subset (H.orbit_param hd line (hZ hz))))
      (open_slice H.op d).connectedComponentIn
      ((bounded_slice hb hd).subset (connectedComponentIn_subset _ _))
  · apply Subset.antisymm
    · rintro t ⟨z, hz, ht⟩
      have hP : z ∈ P := ⟨coord d z, H.orbit_param hd line hz, point_coord hd (line _ hz)⟩
      have hJz : z ∈ J := ⟨ho hz, fun h => h.2 hP⟩
      obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hJz))
      exact mem_sUnion.mpr ⟨C w, mem_image_of_mem _ hw,
        by unfold C; rwa [connectedComponentIn_eq hwz]⟩
    · intro t ht
      obtain ⟨_, ⟨z, hz, rfl⟩, htz⟩ := mem_sUnion.mp ht
      exact ⟨z, hZ hz, htz⟩

end RealMultipliers
