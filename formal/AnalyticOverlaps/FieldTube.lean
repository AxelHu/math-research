import AnalyticOverlaps.FieldPolynomials

/-!
# Uniform estimates on compact trajectory families

No differentiability of the dependence on initial conditions is
assumed. A single compact set contains all the indicated trajectories.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

/-- The time interval includes its endpoints, with one-sided
derivatives there. The guard K may contain extra compact sets. -/
structure Paths (f : ℂ → ℂ) (J K : Set ℂ) (T : ℝ) (X : ℝ → ℂ → ℂ) : Prop where
  time : 0 < T
  start : ∀ x ∈ J, X 0 x = x
  inside : ∀ x ∈ J, ∀ t ∈ Icc 0 T, X t x ∈ K
  equation : ∀ x ∈ J, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun u => X u x) (f (X t x)) (Icc 0 T) t

structure FlowTube (Ω K L : Set ℂ) (f : ℂ → ℂ) (r C : ℝ) : Prop where
  compact : IsCompact L
  inner : K ⊆ L
  outer : L ⊆ Ω
  radius : 0 < r
  big : 1 ≤ C
  velocity : ∀ x ∈ K, ‖f x‖ ≤ C
  near : ∀ x ∈ K, ∀ y : ℂ, ‖y - x‖ ≤ r → y ∈ L ∧ ‖f y - f x‖ ≤ C * ‖y - x‖

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω J K L : Set ℂ}
variable {f : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {r C T t s : ℝ}

theorem Available.tube (h : Available Ω φ f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ Ω) : ∃ L r C, FlowTube Ω K L f r C := by
  obtain ⟨r, hr, hs⟩ := hc.exists_cthickening_subset_open ho hk
  have hf := h.analytic ho
  have hL : IsCompact (cthickening r K) := hc.cthickening
  obtain ⟨A, ha⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hk)
  obtain ⟨B, hb⟩ := hL.exists_bound_of_continuousOn (hf.deriv.continuousOn.mono hs)
  let M := max 1 (max A B)
  refine ⟨cthickening r K, r, M, hL, self_subset_cthickening _, hs, hr, le_max_left _ _,
    fun z hz => (ha z hz).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro x hx y hy
  have him : closedBall x r ⊆ cthickening r K := closedBall_subset_cthickening hx r
  have hy' : y ∈ closedBall x r := by rwa [mem_closedBall, dist_eq_norm]
  refine ⟨him hy', ?_⟩
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hf _ (hs (him hu))).differentiableAt)
    (fun u hu => (hb _ (him hu)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (mem_closedBall_self hr.le) hy'

lemma FlowTube.positive (h : FlowTube Ω K L f r C) : 0 < C := zero_lt_one.trans_le h.big

lemma Paths.speed (h : Paths f J K T X) (hb : FlowTube Ω K L f r C)
    {x : ℂ} (hx : x ∈ J) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖X t x - X s x‖ ≤ C * ‖t - s‖ :=
  (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (h.equation x hx) (fun u hu => hb.velocity _ (h.inside x hx u hu)) hs ht

lemma Paths.local_error (h : Paths f J K T X) (hb : FlowTube Ω K L f r C)
    {x : ℂ} (hx : x ∈ J) {u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : s + u ≤ T)
    (hr : C * u ≤ r) :
    ‖X (s + u) x - X s x - (u : ℂ) * f (X s x)‖ ≤ (C * (C * u)) * u := by
  let v := f (X s x)
  let F := fun t : ℝ => X t x - (t : ℂ) * v
  have hsub : Icc s (s + u) ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hs' : s ∈ Icc s (s + u) := left_mem_Icc.mpr (by linarith)
  have ht' : s + u ∈ Icc s (s + u) := right_mem_Icc.mpr (by linarith)
  have hd (t : ℝ) (hts : t ∈ Icc s (s + u)) :
      HasDerivWithinAt F (f (X t x) - v) (Icc s (s + u)) t := by
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v t := by
      simpa only [Complex.real_smul, one_smul] using (hasDerivAt_id' t).smul_const v
    exact ((h.equation x hx t (hsub hts)).mono hsub).sub hlin.hasDerivWithinAt
  have hm (t : ℝ) (hts : t ∈ Icc s (s + u)) : ‖f (X t x) - v‖ ≤ C * (C * u) := by
    have hp : ‖t - s‖ ≤ u := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts.1)]
      linarith [hts.2]
    have hv := (h.speed hb hx (hsub hs') (hsub hts)).trans
      (mul_le_mul_of_nonneg_left hp hb.positive.le)
    exact (hb.near _ (h.inside _ hx _ (hsub hs')) _ (hv.trans hr)).2.trans
      (mul_le_mul_of_nonneg_left hv hb.positive.le)
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hm hs' ht'
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hu] at he
  rw [show X (s + u) x - X s x - (u : ℂ) * f (X s x) = F (s + u) - F s by
    dsimp [F, v]; push_cast; ring]
  exact he

end AnalyticOverlaps.Field
