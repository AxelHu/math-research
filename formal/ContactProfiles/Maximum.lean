import ContactProfiles.Section

/-! Attainment and right continuity on closed sets of allowed contacts. -/

noncomputable section
open Set Filter Topology

namespace ContactProfiles.Section

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable (S : Section X E)

/-- The parameter bound cuts out a compact set even at the zero budget. -/
theorem compact_pairs {P : Set X} (hP : IsClosed P) (t : ℝ) :
    IsCompact {z : X × E | z.1 ∈ P ∧ ‖z.2‖ ≤ t ∧ S.Contact z.1 z.2} := by
  have h := (hP.isCompact.prod (isCompact_closedBall (0 : E) t)).inter_right
    S.closed_contacts
  apply h.of_isClosed_subset
  · exact (hP.preimage continuous_fst).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter S.closed_contacts)
  · intro z hz
    exact ⟨⟨hz.1, Metric.mem_closedBall.mpr (by simpa using hz.2.1)⟩, hz.2.2⟩

theorem compact_heights {P : Set X} (hP : IsClosed P) (t : ℝ) :
    IsCompact (S.heights P t) := by
  have h := (S.compact_pairs hP t).image (S.continuous_F.comp continuous_fst)
  have heq : S.heights P t = insert 0
      ((fun z : X × E => S.F z.1) ''
       {z : X × E | z.1 ∈ P ∧ ‖z.2‖ ≤ t ∧ S.Contact z.1 z.2}) := by
    ext a
    constructor
    · rintro (rfl | ⟨x, hx, p, hp, hc, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(x,p), ⟨hx, hp, hc⟩, rfl⟩
    · rintro (rfl | ⟨⟨x,p⟩, ⟨hx,hp,hc⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, p, hp, hc, rfl⟩
  rw [heq]
  exact h.insert 0

theorem attained {P : Set X} (hP : IsClosed P) {t : ℝ} (ht : 0 < S.profile P t) :
    ∃ x ∈ P, ∃ p : E, ‖p‖ ≤ t ∧ S.Contact x p ∧ S.F x = S.profile P t := by
  have h : S.profile P t ∈ S.heights P t :=
    (S.compact_heights hP t).sSup_mem ⟨0, Or.inl rfl⟩
  exact h.resolve_left ht.ne'

/-- Minimize the norm needed to reach any strictly higher threshold. -/
theorem threshold_gap {P : Set X} (hP : IsClosed P) {t b : ℝ} (hb : S.profile P t < b) :
    ∃ u > t, ∀ v < u, S.profile P v < b := by
  let C := {z : X × E | z.1 ∈ P ∧ ‖z.2‖ ≤ t + 1 ∧ S.Contact z.1 z.2}
  let Q := C ∩ {z | b ≤ S.F z.1}
  have hQ : IsCompact Q :=
    (S.compact_pairs hP (t+1)).inter_right
      (isClosed_le continuous_const (S.continuous_F.comp continuous_fst))
  have aux (v : ℝ) (hv : v ≤ t + 1) (hvb : b ≤ S.profile P v) :
      ∃ z ∈ Q, ‖z.2‖ ≤ v := by
    obtain ⟨x, hx, p, hp, hc, heq⟩ :=
      S.attained hP (((S.profile_nonneg P t).trans_lt hb).trans_le hvb)
    exact ⟨(x,p), ⟨⟨hx, hp.trans hv, hc⟩, hvb.trans heq.ge⟩, hp⟩
  by_cases h : Q.Nonempty
  · obtain ⟨z, hz, hzmin⟩ := hQ.exists_isMinOn h continuous_snd.norm.continuousOn
    have hz1 : t < ‖z.2‖ := by
      by_contra! hz'
      exact hb.not_ge (hz.2.trans (S.le_profile hz.1.1 hz' hz.1.2.2))
    refine ⟨‖z.2‖, hz1, ?_⟩
    intro v hv
    by_contra! hvb
    obtain ⟨w, hw, hnorm⟩ := aux v (hv.le.trans hz.1.2.1) hvb
    exact hv.not_ge ((hzmin hw).trans hnorm)
  · refine ⟨t+1, by linarith, ?_⟩
    intro v hv
    by_contra! hvb
    obtain ⟨w, hw, _⟩ := aux v hv.le hvb
    exact h ⟨w, hw⟩

theorem profile_right {P : Set X} (hP : IsClosed P) (t : ℝ) :
    ContinuousWithinAt (S.profile P) (Ici t) t := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact ha.trans_le (S.profile_mono Subset.rfl hv)
  · intro b hb
    obtain ⟨u, hu, h⟩ := S.threshold_gap hP hb
    filter_upwards [Ico_mem_nhdsGE hu] with v hv
    exact h v hv.2

theorem omega_right (t : ℝ) : ContinuousWithinAt S.omega (Ici t) t :=
  S.profile_right isClosed_univ t

end ContactProfiles.Section
