import RealMultipliers.SpeedProducts

/-! Weighted derivative decay gives weighted oscillation on the whole
domain. Only one fixed length is discarded on the right. -/

noncomputable section
open Filter Set Topology Metric
namespace RealMultipliers.Speeds
open Discount

variable {ι : Type*} [Finite ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r θ : ℝ} {a : ι → ℝ}
    (S : Speeds Ω φ r θ a)
include S

theorem weighted_diameter :
    ∃ D : ℝ, 0 < D ∧ ∀ w : List ι, ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (word φ w x) (word φ w y) ≤ D * (r ^ w.length * value a w) := by
  have F := S.family
  obtain ⟨δ, hδ, hsub⟩ := F.core_compact.exists_cthickening_subset_open
    F.domain.op F.core_subset
  obtain ⟨C, hC, hder⟩ := S.compact_derivative F.core_compact.cthickening hsub
  obtain ⟨q, hq, hq1, ⟨B, hB, hdiam⟩, _⟩ := F.uniform_decay
  have ht : Tendsto (fun n : ℕ => B * q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul B
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hδ)).exists
  obtain ⟨R, hR, hbound⟩ := (Metric.isBounded_iff_exists_ge 1).mp F.domain.bounded
  have hr := S.pos
  have hθ := S.lower
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hfloor : ∀ w : List ι, w.length ≤ m → (r*θ)^m ≤ r^w.length * value a w := by
    intro w hw
    have hle : r*θ ≤ 1 := mul_le_one₀ S.small.le hθ.le S.strict.le
    apply (pow_le_pow_of_le_one (by positivity) hle hw).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (S.value_lower _) (by positivity)
  let D := (R + C * δ) / (r*θ)^m
  have hD : 0 < D := by unfold D; positivity
  have hcover : ∀ w : List ι, w.length ≤ m → R + C * δ ≤ D * (r ^ w.length * value a w) := by
    intro w hw
    exact (div_mul_cancel₀ _ (show (r*θ)^m ≠ 0 by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_left (hfloor w hw) hD.le)
  refine ⟨D, hD, fun w x hx y hy => ?_⟩
  by_cases hlen : w.length ≤ m
  · exact (hbound (F.maps w hx) (F.maps w hy)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (hcover w hlen))
  let u := w.take (w.length - m)
  let v := w.drop (w.length - m)
  have hv : v.length = m := by unfold v; rw [List.length_drop]; omega
  have hv' : v ≠ [] := fun he => by rw [he, List.length_nil] at hv; omega
  have hw' : w = u ++ v := (List.take_append_drop _ _).symm
  have hcore : word φ v y ∈ core Ω φ := F.maps_core ⟨v, hv', rfl⟩ hy
  have hd : dist (word φ v x) (word φ v y) ≤ δ := by
    apply (hdiam v hv' x hx y hy).trans
    rw [hv]
    exact hm'.le
  have hball := closedBall_subset_cthickening hcore δ
  have hl := (convex_closedBall (word φ v y) δ).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (F.hol u _ (hsub (hball hz))).differentiableAt)
    (fun z hz => hder u z (hball hz)) (mem_closedBall_self hδ.le) hd
  rw [← dist_eq_norm, ← dist_eq_norm] at hl
  have hcat : value a (u ++ v) = value a u * value a v := by simp [value]
  rw [hw', word_append, Function.comp_apply, Function.comp_apply,
    List.length_append, hcat, pow_add]
  have hu := S.value_pos u
  apply hl.trans
  calc
    _ ≤ C * (r^u.length * value a u) * δ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = r^u.length * value a u * (C*δ) := by ring
    _ ≤ r^u.length * value a u * (D * (r ^ v.length * value a v)) := by
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left hR'.le).trans (hcover v hv.le)) (by positivity)
    _ = _ := by ring

theorem diameter : DiameterRate Ω φ r := by
  obtain ⟨D, hD, he⟩ := S.weighted_diameter
  exact ⟨D, hD, fun w _ x hx y hy => (he w x hx y hy).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg S.pos.le _) (S.value_small w)) hD.le)⟩

end RealMultipliers.Speeds
