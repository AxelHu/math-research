import HolomorphicOverlaps.PlaneCircle

/-!
# The reverse testing compacta are actual disjoint round disks
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric
open scoped ComplexConjugate

variable {c q b z : ℂ} {r τ : ℝ} {A : Set ℂ}

lemma poleMap_image (ht : 0 < τ) (hq : q ∉ A) :
    z ∈ poleMap b q τ '' A ↔ b ≠ z ∧ poleMap q b τ z ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn := sub_ne_zero.mp (pole_ne hq y hy)
    exact ⟨(poleMap_ne _ ht hn).symm, by rwa [poleMap_inverse _ ht hn]⟩
  rintro ⟨hn, hz⟩
  exact ⟨_, hz, poleMap_inverse _ ht hn⟩

lemma poleMap_disk_test (ht : 0 < τ) (hq : q ∉ closedBall c r) :
    z ∈ poleMap b q τ '' closedBall c r ↔
      ‖(c - q) * (z - b) + τ‖ ≤ r * ‖z - b‖ := by
  rw [poleMap_image ht hq]
  by_cases hn : b = z
  · subst z
    simp [Complex.norm_real, abs_of_pos ht, ht.not_ge]
  rw [and_iff_right hn, mem_closedBall, dist_eq_norm]
  have hv := sub_ne_zero.mpr hn
  have he : (poleMap q b τ z - c) * (z - b) = -((c - q) * (z - b) + τ) := by
    rw [poleMap_formula]
    field_simp
    ring
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))), ← norm_mul,
    he, norm_neg]

theorem Round.pole_image (h : Round A) (ht : 0 < τ) (hq : q ∉ A) (b : ℂ) :
    Round (poleMap b q τ '' A) := by
  obtain ⟨c, r, hr, rfl⟩ := h
  have ha : r < ‖c - q‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_not_ge (mt mem_closedBall.mpr hq)
  let d := ‖c - q‖^2 - r^2
  have hp : 0 < d := sub_pos.mpr ((sq_lt_sq₀ hr (norm_nonneg _)).mpr ha)
  refine ⟨b - τ * conj (c - q) / d, τ * r / d, by positivity, ?_⟩
  ext z
  rw [poleMap_disk_test ht hq, circle_test _ _ ht hr rfl hp, circle_recenter _ _ _ hp]

end HolomorphicOverlaps
