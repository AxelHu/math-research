import CoordinateLaws.OrderVertices
import CoordinateLaws.OrderTangent

/-! The worst finite order of a fixed table is attained at zero or at
an actual tie between two maximizing count vectors of different slopes.
The order-infinity gap is zero by the existing extraction theorem. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι]

def loss (c : ι → ℕ) (q : ℝ) :=
  sInf {v : ℝ | ∃ d, Feasible c d ∧ gap c d q = v}

theorem loss_at_max {q : ℝ} {c d : ι → ℕ} (hd : Maximizes q c d) :
    loss c q = gap c d q := by
  have hl : IsLeast {v : ℝ | ∃ e, Feasible c e ∧ gap c e q = v} (gap c d q) := by
    refine ⟨⟨d, hd.1, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact sub_le_sub (le_refl _) (hd.2 e he)
  exact hl.csInf_eq

variable [Nonempty ι]

theorem loss_nonneg {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    0 ≤ loss c q := by
  obtain ⟨_, _, hd⟩ := finite_maximum hq hc
  rw [loss_at_max hd]
  exact sub_nonneg.mpr ((extract hc hq).1 _ hd.1.2 hd.1.1)

theorem loss_value {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    ∃ k ∈ levels c, let d := candidate q c k
      Maximizes q c d ∧
      loss c q = log ((∑ i, (c i : ℝ) ^ q) / value q d) / (1 + q) := by
  obtain ⟨k, hk, hd⟩ := finite_maximum hq hc
  exact ⟨k, hk, hd, (loss_at_max hd).trans (loss_formula hc q _)⟩

theorem vertex_dominates {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hc : ∀ i, 0 < c i) (hd : Maximizes q c d) :
    ∃ t ∈ vertices c, Maximizes t c d ∧ loss c q ≤ loss c t := by
  rcases le_or_gt (slopeSum c d (gap c d q) q) 0 with hs | hs
  · obtain ⟨t, htq, ht, htd⟩ := left_vertex hq hd
    refine ⟨t, mem_vertices.mpr ht, htd, ?_⟩
    rw [loss_at_max hd, loss_at_max htd]
    exact gap_step c d hq ht.1 (mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr htq))
  · obtain ⟨t, hqt, ht, htd⟩ :=
      right_vertex hq hd (positive_slope hq hc hd.1 hs)
    refine ⟨t, mem_vertices.mpr ht, htd, ?_⟩
    rw [loss_at_max hd, loss_at_max htd]
    exact gap_step c d hq ht.1 (mul_nonneg hs.le (sub_nonneg.mpr hqt))

theorem worst_order {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    ∃ q ∈ vertices c, Critical c q ∧ IsGreatest {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ loss c t = v}
      (loss c q) := by
  have hne : (vertices c).Nonempty := ⟨0, mem_vertices.mpr (critical_zero c)⟩
  obtain ⟨q, hq, hbest⟩ := (vertices c).exists_max_image (loss c) hne
  have hcrit := mem_vertices.mp hq
  refine ⟨q, hq, hcrit, ⟨q, hcrit.1, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨_, _, hd⟩ := finite_maximum ht hc
  obtain ⟨v, hv, _, hle⟩ := vertex_dominates ht hc hd
  exact hle.trans (hbest v hv)

end CoordinateLaws.Optimal
