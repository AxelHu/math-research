import ContactProfiles.Affine
import ContactProfiles.Lifts

/-! Attainment at height zero and a common small-budget consequence. -/

noncomputable section
open Set Filter Topology Asymptotics

namespace ContactProfiles

variable {X E Y : Type*} [TopologicalSpace X] [CompactSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Section X E}

/-- The full compact profile is a maximum at every nonnegative budget
as soon as there is an old zero. No uniqueness is needed. -/
theorem Section.omega_attained [ProperSpace E] {r : X} (hr : S.F r = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ x p, ‖p‖ ≤ t ∧ S.Contact x p ∧ S.F x = S.omega t := by
  rcases (S.omega_nonneg t).eq_or_lt with h0 | h
  · refine ⟨r, 0, by simpa using ht, ⟨?_, ?_⟩, hr.trans h0⟩
    · intro y
      rw [map_zero, add_zero]
      exact S.nonneg _
    · rw [map_zero, add_zero, hr]
  · obtain ⟨x, _, p, hp, hc, he⟩ := S.attained isClosed_univ h
    exact ⟨x, p, hp, hc, he⟩

/-- Sublinear growth passes to the original cone without requiring
a closed locus of actual contacts or an attained supremum. -/
theorem QuotientData.actual_littleO (Q : QuotientData S Y) (hd : Dense Q.actual) :
    Q.actualProfile =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := by
  apply isLittleO_iff.mpr
  intro δ hδ
  filter_upwards [isLittleO_iff.mp S.omega_littleO hδ] with t ht
  have h0 : 0 ≤ Q.actualProfile t := by
    rw [Q.actualProfile_eq hd]
    exact S.profile_nonneg _ _
  rw [Real.norm_of_nonneg h0]
  rw [Real.norm_of_nonneg (S.omega_nonneg t)] at ht
  exact (Q.actualProfile_le hd t).trans ht

end ContactProfiles
