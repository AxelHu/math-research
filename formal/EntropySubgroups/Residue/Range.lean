import EntropySubgroups.Residue.Bounds
import EntropySubgroups.Residue.Continuity

/-!
# Attaining every intermediate residue entropy

The small- and large-scale limits furnish a compact interval of positive
scales with endpoint values on opposite sides of the target. Monotonicity
of the entropy as a function of scale is not needed.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace EntropySubgroups.Residue

theorem exists_h_eq (p : ℕ) [NeZero p] {t : ℝ} (ht : 0 < t) (hu : t < log p) :
    ∃ s : ℝ, 0 < s ∧ h p s = t := by
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨a,ha,hl⟩ := (hp.and ((h_zero p).eventually_lt_const ht)).exists
  obtain ⟨b,hab,hr⟩ := ((eventually_gt_atTop a).and ((h_top p).eventually_const_lt hu)).exists
  have hc : ContinuousOn (h p) (Set.Icc a b) :=
    (h_continuousOn p).mono (fun _ hx => ha.trans_le hx.1)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hab.le hc (show t ∈ Set.Icc (h p a) (h p b)
    from ⟨hl.le, hr.le⟩)
  exact ⟨s, ha.trans_le hs.1, he⟩

end EntropySubgroups.Residue
