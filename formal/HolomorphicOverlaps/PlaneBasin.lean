import HolomorphicOverlaps.PlaneGiven

/-!
# A local attracting disk without convexity of the original domain
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {Ω : Set ℂ} {o μ : ℂ} {F : ℂ → ℂ}

theorem Regular.small_ball (h : Regular Ω F) (hd : IsOpen Ω) (ho : o ∈ Ω)
    (hf : F o = o) (hm : deriv F o = μ) (hs : ‖μ‖ < 1) :
    ∃ r > 0, ball o r ⊆ Ω ∧ ∃ ρ, Attractor (ball o r) F o μ ρ := by
  obtain ⟨ρ, hp, hρ⟩ := exists_between hs
  have hp' := (norm_nonneg _).trans hp.le
  have ha : AnalyticOnNhd ℂ (dslope F o) Ω :=
    ((Complex.differentiableOn_dslope (hd.mem_nhds ho)).mpr
      h.analytic.differentiableOn).analyticOnNhd hd
  have hr : ‖dslope F o o‖ < ρ := by rwa [dslope_same, hm]
  obtain ⟨r, hr', hr''⟩ := Metric.mem_nhds_iff.mp (inter_mem (hd.mem_nhds ho)
    ((ha o ho).continuousAt.norm.eventually (gt_mem_nhds hr)))
  have hsub : ball o r ⊆ Ω := hr''.trans inter_subset_left
  have hle (x : ℂ) (hx : x ∈ ball o r) : ‖F x - o‖ ≤ ρ * ‖x - o‖ := by
    have h₁ : ‖dslope F o x‖ < ρ := (hr'' hx).2
    have he := norm_dslope_pair F o x
    rw [hf] at he
    rw [he]
    exact mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _)
  refine ⟨r, hr', hsub, ρ, isOpen_ball, isBounded_ball, h.analytic.mono hsub, ?_,
    mem_ball_self hr', hf, hm, hm ▸ h.noncritical _ ho, hp', hρ, hle⟩
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have hx' := mem_ball.mp hx
  rw [dist_eq_norm] at hx'
  exact (hle x hx).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hρ.le).trans_lt hx')

lemma Regular.iterates (h : Regular Ω F) (n : ℕ) : Regular Ω (F^[n]) := by
  induction n with
  | zero => exact ⟨analyticOnNhd_id, mapsTo_id _, fun x _ => by simp⟩
  | succ n ih => rw [iterate_succ']; exact h.comp ih

end HolomorphicOverlaps
