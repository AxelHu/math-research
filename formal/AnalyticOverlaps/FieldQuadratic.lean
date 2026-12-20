import AnalyticOverlaps.FieldGenerate

/-!
# A uniform quadratic remainder on compact sets

The same radius and the same bound apply to all base points of
the compact set. No convexity of the ambient open set is needed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {F : ℂ → ℂ} {Ω K : Set ℂ} {x y : ℂ} {r C : ℝ}

lemma quadratic_disk (hxy : y ∈ closedBall x r)
    (hF : AnalyticOnNhd ℂ F (closedBall x r))
    (h₂ : ∀ u ∈ closedBall x r, ‖deriv (deriv F) u‖ ≤ C) (hp : 0 ≤ C) :
    ‖F y - F x - deriv F x * (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  let s := ‖y - x‖
  have hs : s ≤ r := by simpa only [s, mem_closedBall, dist_eq_norm] using hxy
  have ht : closedBall x s ⊆ closedBall x r := closedBall_subset_closedBall hs
  have hx : x ∈ closedBall x s := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ closedBall x s := by simp [s, mem_closedBall, dist_eq_norm]
  let G := fun z => F z - deriv F x * z
  have hd (z : ℂ) (hz : z ∈ closedBall x s) :
      HasDerivAt G (deriv F z - deriv F x) z := by
    have hf := (hF z (ht hz)).differentiableAt.hasDerivAt
    simpa only [G, mul_one] using hf.sub ((hasDerivAt_id' z).const_mul (deriv F x))
  have hb (z : ℂ) (hz : z ∈ closedBall x s) : ‖deriv G z‖ ≤ C * s := by
    rw [(hd z hz).deriv]
    have hl := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hF.deriv u (ht hu)).differentiableAt)
      (fun u hu => h₂ u (ht hu)) hx hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hl.trans (mul_le_mul_of_nonneg_left hz hp)
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) hb hx hy
  rw [show G y - G x = F y - F x - deriv F x * (y - x) by dsimp [G]; ring] at h
  exact h.trans (le_of_eq (by unfold s; ring))

structure UniformJet (F : ℂ → ℂ) (K Ω : Set ℂ) (r C : ℝ) : Prop where
  radius : 0 < r
  positive : 0 < C
  room : ∀ x ∈ K, closedBall x r ⊆ Ω
  slope : ∀ x ∈ K, ‖deriv F x‖ ≤ C
  error : ∀ x ∈ K, ∀ y ∈ closedBall x r,
    ‖F y - F x - deriv F x * (y - x)‖ ≤ C * ‖y - x‖ ^ 2

theorem uniform_jet (hF : AnalyticOnNhd ℂ F Ω) (ho : IsOpen Ω)
    (hK : IsCompact K) (hk : K ⊆ Ω) : ∃ r C, UniformJet F K Ω r C := by
  obtain ⟨δ, hp, hs⟩ := hK.exists_cthickening_subset_open ho hk
  obtain ⟨A, ha⟩ := hK.exists_bound_of_continuousOn (hF.deriv.continuousOn.mono hk)
  obtain ⟨B, hb⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    (hF.deriv.deriv.continuousOn.mono hs)
  let M := max 1 (max A B)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht (x : ℂ) (hx : x ∈ K) : closedBall x δ ⊆ Ω :=
    (closedBall_subset_cthickening hx δ).trans hs
  refine ⟨δ, M, hp, hm, ht, ?_, ?_⟩
  · exact fun x hx => (ha _ hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro x hx y hy
  apply quadratic_disk hy (hF.mono (ht x hx)) _ hm.le
  intro u hu
  exact (hb u (closedBall_subset_cthickening hx δ hu)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end AnalyticOverlaps.Field
