import AnalyticOverlaps.FieldLocal
import AnalyticOverlaps.FieldLift

/-!
# Building the small comparison from the original positive words

All estimates for the relative displacement use just one lower
Lipschitz constant and a sup bound on the difference of the two words.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology
open scoped ComplexConjugate

def discrepancy (Ω : Set ℂ) (P Q : ℂ → ℂ) (z : ℂ) :=
  Function.invFunOn P Ω (Q z) - z

variable {Ω Ψ J : Set ℂ} {P Q : ℂ → ℂ} {κ r δ : ℝ}

structure Close (Ω : Set ℂ) (P Q : ℂ → ℂ) (κ r δ : ℝ) : Prop where
  first : Branch Ω P
  second : Branch Ω Q
  open_domain : IsOpen Ω
  room : closedBall (0 : ℂ) (64 * r) ⊆ Ω
  radius : 0 < r
  lower : LowerOn Ω P κ
  positive : 0 < κ
  small : δ ≤ 4 * r
  gap : ∀ z ∈ closedBall (0 : ℂ) (32 * r), ‖Q z - P z‖ ≤ κ * δ

namespace Close

lemma domain (h : Close Ω P Q κ r δ) :
    closedBall (0 : ℂ) (32 * r) ⊆ Ω :=
  (closedBall_subset_closedBall (by linarith [h.radius])).trans h.room

lemma preimage (h : Close Ω P Q κ r δ) {z : ℂ} (hz : z ∈ closedBall 0 (32 * r)) :
    Function.invFunOn P Ω (Q z) ∈ ball (0 : ℂ) (64 * r) ∧
      P (Function.invFunOn P Ω (Q z)) = Q z := by
  obtain ⟨u, hu, he⟩ := h.lower.lift h.positive h.first h.radius h.room hz
    ((h.gap z hz).trans (mul_le_mul_of_nonneg_left h.small h.positive.le))
  rw [← he, (h.lower.injOn h.positive).leftInvOn_invFunOn
    (h.room (ball_subset_closedBall hu))]
  exact ⟨hu, rfl⟩

lemma analytic (h : Close Ω P Q κ r δ) :
    AnalyticOnNhd ℂ (discrepancy Ω P Q) (closedBall 0 (32 * r)) := by
  intro z hz
  obtain ⟨hu, he⟩ := h.preimage hz
  have hi : AnalyticAt ℂ (Function.invFunOn P Ω) (Q z) := by
    rw [← he]
    exact h.lower.analytic_inverse h.positive h.first h.open_domain
      (h.room (ball_subset_closedBall hu))
  exact (hi.comp (h.second.analytic _ (h.domain hz))).sub analyticAt_id

lemma bound (h : Close Ω P Q κ r δ) {z : ℂ} (hz : z ∈ closedBall 0 (32 * r)) :
    ‖discrepancy Ω P Q z‖ ≤ δ := by
  obtain ⟨hu, he⟩ := h.preimage hz
  have he' := h.lower _ (h.room (ball_subset_closedBall hu)) _ (h.domain hz)
  rw [he] at he'
  exact le_of_mul_le_mul_left (he'.trans (h.gap _ hz)) h.positive

lemma real (h : Close Ω P Q κ r δ) :
    RealOn (closedBall 0 (32 * r)) (discrepancy Ω P Q) := by
  intro x hx
  obtain ⟨hu, he⟩ := h.preimage hx
  let y := Function.invFunOn P Ω (Q x)
  have hconj : conj y ∈ ball (0 : ℂ) (64 * r) := by
    simpa only [y, mem_ball_zero_iff, Complex.norm_conj] using hu
  have hEq : P (conj y) = P y := by
    rw [h.first.reflection (by linarith [h.radius]) (ball_subset_closedBall.trans h.room) hu,
      show P y = Q x from he]
    exact Complex.conj_eq_iff_im.mpr (h.second.real _ (h.domain hx))
  have hey := h.lower.injOn h.positive (h.room (ball_subset_closedBall hconj))
    (h.room (ball_subset_closedBall hu)) hEq
  change (y - (x : ℂ)).im = 0
  rw [Complex.sub_im, Complex.conj_eq_iff_im.mp hey, Complex.ofReal_im, sub_zero]

theorem smallComparison (h : Close Ω P Q κ r δ) (hδ : δ ≤ 1)
    (hs : Ψ ⊆ closedBall 0 (2 * r)) (hne : ¬ EqOn P Q J) :
    SmallComparison P Q (discrepancy Ω P Q) Ψ J r := by
  have hsub : Ψ ⊆ closedBall (0 : ℂ) (32 * r) :=
    hs.trans (closedBall_subset_closedBall (by linarith [h.radius]))
  refine ⟨⟨h.radius, h.analytic.differentiableOn, fun _ hz => (h.bound hz).trans hδ⟩,
    fun _ hz => h.real _ (hsub hz), ?_, hne⟩
  intro z hz
  rw [discrepancy, add_sub_cancel]
  exact (h.preimage (hsub hz)).2

end Close
end AnalyticOverlaps.Field
