import AnalyticOverlaps.FieldHeight
import AnalyticOverlaps.FieldWords

/-!
# Constructing the budget from analytic data

On the small working disk only the elementary comparison identity
and the real-axis condition are assumed. The larger disk is used
to control zeros. No derivative estimate or zero count is required
of the input sequence.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {Ω J : Set ℂ} {P Q W : ℂ → ℂ} {x : ℂ} {d r b : ℝ} {c : ℕ}

/-- A genuine nontrivial comparison on J. -/
structure SmallComparison (P Q W : ℂ → ℂ) (Ω J : Set ℂ) (r : ℝ) : Prop where
  disk : DiskBound W r
  real : RealOn Ω W
  comparison : ∀ z ∈ Ω, P (z + W z) = Q z
  distinct : ¬ EqOn P Q J

lemma budget_coefficient {ε : ℝ} {m : ℕ} (hr : 0 < r)
    (hc : 1 + 8 * d / r ≤ c) (he : 0 < ε) (hed : ε ≤ d) :
    (m : ℝ) / ε + 8 * m / r ≤ ((c * m : ℕ) : ℝ) / ε := by
  have hs := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hed (by norm_num : (0 : ℝ) ≤ 8)) hr.le)
  have hm : 1 + 8 * ε / r ≤ c := (add_le_add le_rfl hs).trans hc
  rw [Nat.cast_mul, le_div_iff₀ he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg m))
  exact le_of_eq (by field_simp)

lemma SmallComparison.maximum (h : SmallComparison P Q W Ω J r)
    (hJ : IsCompact J) (hsub : J ⊆ closedBall 0 r) (hj : J ⊆ Ω) :
    ∃ x ∈ J, 0 < ‖W x‖ ∧ ∀ y ∈ J, ‖W y‖ ≤ ‖W x‖ := by
  have hne : ∃ y ∈ J, W y ≠ 0 := by
    by_contra! hz
    apply h.distinct
    intro y hy
    simpa [hz y hy] using h.comparison y (hj hy)
  obtain ⟨y, hy, hw⟩ := hne
  have hsub' : J ⊆ closedBall (0 : ℂ) (32 * r) :=
    hsub.trans (closedBall_subset_closedBall (by linarith [h.disk.radius]))
  obtain ⟨x, hx, hm⟩ := hJ.exists_isMaxOn ⟨y, hy⟩
    (h.disk.diff.continuousOn.norm.mono hsub')
  exact ⟨x, hx, (norm_pos_iff.mpr hw).trans_le (hm hy), fun _ hy' => hm hy'⟩

theorem SmallComparison.toBudget (h : SmallComparison P Q W Ω J r)
    (hΩ : Ω ⊆ closedBall 0 (2 * r)) (hx : ‖x‖ ≤ r)
    (hp : 0 < ‖W x‖) (hmax : ∀ y ∈ J, ‖W y‖ ≤ ‖W x‖)
    (hm : 2 ≤ height ‖W x‖)
    (hc : 1 + 8 * d / r ≤ c) (hc' : 0 < c)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : b ^ (2 * c) = 1 / 2) :
    Budget P Q W Ω J d b (c * height ‖W x‖) := by
  have hr := h.disk.radius
  have hz : Ω ⊆ ball (0 : ℂ) (32 * r) :=
    hΩ.trans (closedBall_subset_ball (by linarith))
  have hana : AnalyticOnNhd ℂ W Ω :=
    ((h.disk.diff.mono ball_subset_closedBall).analyticOnNhd isOpen_ball).mono hz
  refine ⟨h.real, hana, fun y hy => (hmax _ hy).trans (height_decay hb hb' he hp hm),
    h.comparison, ?_⟩
  obtain ⟨Z, hcount, hlist⟩ :=
    h.disk.zeroList hx (show 0 < height ‖W x‖ by omega) (height_lower hp)
  refine ⟨Z, hcount.trans (Nat.le_mul_of_pos_left _ hc'), ?_⟩
  intro ε he' hed z hzs hdist
  obtain ⟨hn, hd⟩ := hlist ε he' z (mem_closedBall_zero_iff.mp (hΩ hzs)) hdist
  exact ⟨hn, hd.trans (mul_le_mul_of_nonneg_right (budget_coefficient hr hc he' hed)
    (norm_nonneg _))⟩

end AnalyticOverlaps.Field
