import RealMultipliers.FiniteCurve

/-! The same exponential rate works on every compact set for derivatives
and on the whole domain for diameters of positive words. -/
noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers.Family

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r : ℝ}
variable (F : Family Ω φ)
include F

theorem word_regular (w : List ι) {z : ℂ} (hz : z ∈ Ω) : deriv (word φ w) z ≠ 0 := by
  by_cases hw : w = []
  · subst w
    simp [word]
  · exact no_critical F.domain.op (F.hol w) (F.embeds w hw).inj hz

theorem common_dilation [Finite ι] :
    ∃ r : ℝ, 1 < r ∧ ∀ w : List ι, Dilatable Ω r w.length (word φ w) := by
  obtain ⟨ε, hε, he⟩ := dilation_margin F.domain F.core_compact F.core_subset
  refine ⟨1+ε, lt_add_of_pos_right _ hε, fun w => ?_⟩
  induction w with
  | nil => exact fun x _ => ⟨id, mapsTo_id _, analyticOnNhd_id, rfl, by simp [word]⟩
  | cons i w ih =>
    have hm : MapsTo (φ i) Ω (core Ω φ) := F.maps_core (generator_subset (mem_range_self i))
    have h1 := dilatable_one (F.letter i) hm he
    rw [List.length_cons, Nat.add_comm]
    exact h1.comp ih (F.letter i).hol (F.hol w) (F.maps w)

theorem deriv_estimate (hr : 1 < r) (hd : ∀ w : List ι, Dilatable Ω r w.length (word φ w))
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : List ι, ∀ x ∈ K,
      ‖deriv (word φ w) x‖ ≤ M * (r⁻¹) ^ w.length := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open F.domain.op hs
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp F.domain.bounded
  have hr0 := zero_lt_one.trans hr
  refine ⟨|(M+M) / δ| + 1, by positivity, fun w x hx => ?_⟩
  have hb := (hd w).estimate hr hM hδ
    (ball_subset_closedBall.trans ((closedBall_subset_cthickening hx δ).trans hsub))
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (lt_add_one _).le) (by positivity))

theorem diameter_estimate [Finite ι] (hr : 1 < r)
    (hd : ∀ w : List ι, Dilatable Ω r w.length (word φ w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List ι, w ≠ [] → ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (word φ w x) (word φ w y) ≤ C * (r⁻¹) ^ w.length := by
  obtain ⟨M, hM⟩ := PairBound.compact F.domain hr F.core_compact F.core_subset
  have hr0 := zero_lt_one.trans hr
  refine ⟨(|M| + 1) * r, by positivity, fun w hw x hx y hy => ?_⟩
  obtain h | ⟨u, i, he⟩ := List.eq_nil_or_concat w
  · exact (hw h).elim
  rw [he, List.concat_eq_append, word_append, List.length_append, List.length_singleton,
    comp_apply, comp_apply]
  have hm := F.maps_core (show φ i ∈ products φ from generator_subset (mem_range_self i))
  apply (hM _ (hm hx) _ (hm hy) u.length (word φ u) (F.hol u) (hd u)).trans
  rw [pow_succ, mul_comm ((r⁻¹) ^ u.length), ← mul_assoc, mul_inv_cancel_right₀ hr0.ne']
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (lt_add_one _).le) (by positivity)

theorem uniform_decay [Finite ι] :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w : List ι, w ≠ [] → ∀ x ∈ Ω, ∀ y ∈ Ω,
        dist (word φ w x) (word φ w y) ≤ C * q ^ w.length) ∧
      ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, 0 < M ∧ ∀ w : List ι, ∀ x ∈ K,
        ‖deriv (word φ w) x‖ ≤ M * q ^ w.length := by
  obtain ⟨r, hr, hd⟩ := F.common_dilation
  exact ⟨r⁻¹, inv_pos.mpr (zero_lt_one.trans hr), inv_lt_one_of_one_lt₀ hr,
    F.diameter_estimate hr hd, fun _ hs hK => F.deriv_estimate hr hd hK hs⟩

end RealMultipliers.Family
