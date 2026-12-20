import RealMultipliers.Univalent

/-! Uniform derivative decay by dilating each factor about its orbit value.
No simply-connectedness or bound on the individual derivatives is needed. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers

variable {Ω K : Set ℂ} {f g : ℂ → ℂ} {r : ℝ} {n m : ℕ}

theorem Embeds.compact (F : Embeds Ω f) (D : Domain Ω) :
    IsCompact (closure (f '' Ω)) :=
  (D.bounded.subset F.maps.image_subset).isCompact_closure

/-- A common dilation works for every map with image in the given compact set. -/
theorem dilation_margin (D : Domain Ω) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y ∈ K, y + (ε : ℂ) * (y - x) ∈ Ω := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open D.op hsub
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp D.bounded
  let M := |B| + |B| + 1
  have hM : 0 < M := by unfold M; positivity
  let ε := δ / M
  have hε : 0 < ε := div_pos hδ hM
  refine ⟨ε, hε, fun x hx y hy => hδK (mem_cthickening_of_dist_le _ y δ K hy ?_)⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]
  calc
    _ ≤ ε * M := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      have h1 := hB _ (hsub hx)
      have h2 := hB _ (hsub hy)
      unfold M
      linarith [norm_sub_le y x, le_abs_self B]
    _ = δ := div_mul_cancel₀ _ hM.ne'

/-- At every base point a self-map has the same value and the indicated
multiple of the derivative. The comparison map can depend on the base point. -/
def Dilatable (Ω : Set ℂ) (r : ℝ) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ Ω, ∃ G : ℂ → ℂ, MapsTo G Ω Ω ∧ AnalyticOnNhd ℂ G Ω ∧
    G x = f x ∧ deriv G x = (r : ℂ) ^ n * deriv f x

theorem dilatable_one (F : Embeds Ω f) (hm : MapsTo f Ω K)
    {ε : ℝ} (hε : ∀ x ∈ K, ∀ y ∈ K, y + (ε : ℂ) * (y - x) ∈ Ω) :
    Dilatable Ω (1 + ε) 1 f := by
  intro x hx
  let G := fun z => f z + (ε : ℂ) * (f z - f x)
  refine ⟨G, fun _ hz => hε _ (hm hx) _ (hm hz), ?_, ?_, ?_⟩
  · intro z hz
    have hd := F.hol _ hz
    exact hd.add (analyticAt_const.mul (hd.sub analyticAt_const))
  · simp [G]
  · have hf := (F.hol _ hx).differentiableAt.hasDerivAt
    have he : deriv G x = deriv f x + (ε : ℂ) * deriv f x :=
      (hf.add ((hf.sub_const (f x)).const_mul (ε : ℂ))).deriv
    rw [he, pow_one, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

theorem Dilatable.comp (hf : Dilatable Ω r n f) (hg : Dilatable Ω r m g)
    (af : AnalyticOnNhd ℂ f Ω) (ag : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω Ω) :
    Dilatable Ω r (n+m) (f ∘ g) := by
  intro x hx
  obtain ⟨F, hF, aF, eF, dF⟩ := hf _ (hm hx)
  obtain ⟨G, hG, aG, eG, dG⟩ := hg x hx
  refine ⟨F ∘ G, hF.comp hG, aF.comp aG hG, by rw [comp_apply, eG, eF, comp_apply], ?_⟩
  rw [((aF _ (hG hx)).differentiableAt.hasDerivAt.comp _
      (aG _ hx).differentiableAt.hasDerivAt).deriv,
    ((af _ (hm hx)).differentiableAt.hasDerivAt.comp _
      (ag _ hx).differentiableAt.hasDerivAt).deriv, eG, dF, dG, pow_add]
  ring

theorem Dilatable.iterate (hf : Dilatable Ω r 1 f) (F : Embeds Ω f) (D : Domain Ω)
    (n : ℕ) : Dilatable Ω r n f^[n] := by
  induction n with
  | zero => exact fun x _ => ⟨id, mapsTo_id _, analyticOnNhd_id, rfl, by simp⟩
  | succ n ih =>
    exact ih.comp hf ((F.hol.differentiableOn.iterate F.maps n).analyticOnNhd D.op)
      F.hol F.maps

theorem Dilatable.estimate (hf : Dilatable Ω r n f) (hr : 1 < r)
    {M : ℝ} (hM : ∀ z ∈ Ω, ‖z‖ ≤ M) {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball : ball x δ ⊆ Ω) :
    ‖deriv f x‖ ≤ (M + M) / δ * (r⁻¹) ^ n := by
  have hx := hball (mem_ball_self hδ)
  obtain ⟨G, hm, ha, _, he⟩ := hf _ hx
  have h : MapsTo G (ball x δ) (closedBall (G x) (M + M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ (hm (hball hz))) (hM _ (hm hx)))
  have hd := Complex.norm_deriv_le_div_of_mapsTo_ball (ha.differentiableOn.mono hball) h hδ
  have hp : 0 < r := lt_trans zero_lt_one hr
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_comm] at hd
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hp n)).mpr hd

end RealMultipliers
