import RealMultipliers.Endpoint

/-! Recover the optimal diameter rate on the whole domain by cutting off
one fixed length on the right. -/
noncomputable section
open Filter Set Topology Metric
namespace RealMultipliers

variable {ι : Type*} [Finite ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {q : ℝ}

namespace Family
variable (F : Family Ω φ)
include F

theorem diameter_of_rate (hq : 0 < q) (hs : q < 1) (rate : DerivativeRate Ω φ q) :
    DiameterRate Ω φ q := by
  obtain ⟨δ, hδ, hsub⟩ := F.core_compact.exists_cthickening_subset_open
    F.domain.op F.core_subset
  obtain ⟨C, hC, hder⟩ := rate _ hsub F.core_compact.cthickening
  obtain ⟨r, hr, hr1, ⟨B, hB, hdiam⟩, _⟩ := F.uniform_decay
  have ht : Tendsto (fun n : ℕ => B * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul B
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hδ)).exists
  let M := B + C * δ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M / q^m, by positivity, fun w hw x hx y hy => ?_⟩
  by_cases hlen : w.length ≤ m
  · apply (hdiam w hw _ hx _ hy).trans
    have h1 := mul_le_of_le_one_right hB.le (pow_le_one₀ hr.le hr1.le (n := w.length))
    have h2 : B ≤ M := le_add_of_nonneg_right (by positivity)
    have h3 := pow_le_pow_of_le_one hq.le hs.le hlen
    exact (h1.trans h2).trans ((div_mul_cancel₀ M (pow_ne_zero m hq.ne')).symm.le.trans
      (mul_le_mul_of_nonneg_left h3 (by positivity)))
  · let u := w.take (w.length - m)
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
    rw [hw', word_append, Function.comp_apply, Function.comp_apply,
      List.length_append, hv, pow_add]
    apply hl.trans
    calc
      _ ≤ C * q^u.length * δ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = C * δ * q^u.length := by ring
      _ ≤ M * q^u.length := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity)
      _ = _ := by field_simp

end Family
end RealMultipliers
